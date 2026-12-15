#!/usr/bin/env bash
# Reproducible Live OpenSSL 4.1.1 Oracle Cross-Check for SafeSSL#25 Phase 1 (Fidelity.Cryptography.Kdf)
# Asserts BOTH CLI `openssl version` and linked libcrypto `OpenSSL_version(OPENSSL_VERSION)` == OpenSSL 4.1.1,
# and cross-checks PBKDF2-HMAC-SHA256/384/512, scrypt, and Argon2id outputs byte-for-byte.
set -euo pipefail

BIN="$(realpath "${1:-/home/hhh/repos/Fidelity.Cryptography/tests/build/Fidelity.Cryptography.PasswordKdfTests}")"
echo "ORACLE_BINARY=$BIN"
echo "ORACLE_BINARY_SHA256=$(sha256sum "$BIN" | awk '{print $1}')"
OSSL_VER="$(openssl version)"
echo "OPENSSL_CLI_VERSION=$OSSL_VER"
echo "$OSSL_VER" | grep -q "^OpenSSL 4\.1\.1 "

TMPDIR=$(mktemp -d)
trap 'rm -rf "$TMPDIR"' EXIT

# Verify linked libcrypto OpenSSL_version(OPENSSL_VERSION) via C helper calling EVP_KDF_derive directly.
cat > "$TMPDIR/kdf_oracle.c" << 'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/core_names.h>
#include <openssl/params.h>
#include <openssl/thread.h>

static void print_hex(const unsigned char *buf, size_t len) {
    for (size_t i = 0; i < len; i++) printf("%02x", buf[i]);
    printf("\n");
}

int main(int argc, char **argv) {
    const char *libver = OpenSSL_version(OPENSSL_VERSION);
    if (argc == 2 && strcmp(argv[1], "version") == 0) {
        printf("OPENSSL_LIBCRYPTO_VERSION=%s\n", libver);
        return (strncmp(libver, "OpenSSL 4.1.1 ", 14) == 0) ? 0 : 1;
    }
    if (argc == 2 && strcmp(argv[1], "argon2id_m35") == 0) {
        unsigned char pass[32], salt[16], out[32];
        memset(pass, 1, 32);
        memset(salt, 2, 16);
        uint32_t iter = 3, lanes = 4, memcost = 35, threads = 1;
        EVP_KDF *kdf = EVP_KDF_fetch(NULL, "ARGON2ID", NULL);
        EVP_KDF_CTX *ctx = EVP_KDF_CTX_new(kdf);
        OSSL_PARAM params[7];
        params[0] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_PASSWORD, pass, 32);
        params[1] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, salt, 16);
        params[2] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ITER, &iter);
        params[3] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_LANES, &lanes);
        params[4] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_MEMCOST, &memcost);
        params[5] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_THREADS, &threads);
        params[6] = OSSL_PARAM_construct_end();
        int ok = EVP_KDF_derive(ctx, out, 32, params);
        EVP_KDF_CTX_free(ctx);
        EVP_KDF_free(kdf);
        if (ok != 1) return 2;
        print_hex(out, 32);
        return 0;
    }
    return 3;
}
EOF
cc -O2 "$TMPDIR/kdf_oracle.c" -lcrypto -o "$TMPDIR/kdf_oracle"
"$TMPDIR/kdf_oracle" version

OUT="$("$BIN")"
echo "$OUT"

get_val() {
    echo "$OUT" | grep "^$1=" | head -n1 | cut -d= -f2
}

ossl_hex() {
    tr -d ':\n\r ' | tr '[:upper:]' '[:lower:]'
}

PASS=0
FAIL=0
cmp_kdf() {
    local name="$1"
    local got="$2"
    local exp="$3"
    if [ -n "$got" ] && [ "$got" = "$exp" ]; then
        echo "ORACLE_PASS: $name"
        PASS=$((PASS + 1))
    else
        echo "ORACLE_FAIL: $name got=$got exp=$exp"
        FAIL=$((FAIL + 1))
    fi
}

# 1. PBKDF2-HMAC-SHA256 iter=4096 40B
cmp_kdf "pbkdf2_sha256_4096" "$(get_val ORACLE_PBKDF2_SHA256_4096)" \
    "$(openssl kdf -keylen 40 -kdfopt digest:SHA256 -kdfopt pass:passwordPASSWORDpassword -kdfopt salt:saltSALTsaltSALTsaltSALTsaltSALTsalt -kdfopt iter:4096 PBKDF2 | ossl_hex)"

# 2. PBKDF2-HMAC-SHA384 iter=4096 64B
cmp_kdf "pbkdf2_sha384_4096" "$(get_val ORACLE_PBKDF2_SHA384_4096)" \
    "$(openssl kdf -keylen 64 -kdfopt digest:SHA384 -kdfopt pass:passwordPASSWORDpassword -kdfopt salt:saltSALTsaltSALTsaltSALTsaltSALTsalt -kdfopt iter:4096 PBKDF2 | ossl_hex)"

# 3. PBKDF2-HMAC-SHA512 iter=4096 64B
cmp_kdf "pbkdf2_sha512_4096" "$(get_val ORACLE_PBKDF2_SHA512_4096)" \
    "$(openssl kdf -keylen 64 -kdfopt digest:SHA512 -kdfopt pass:passwordPASSWORDpassword -kdfopt salt:saltSALTsaltSALTsaltSALTsaltSALTsalt -kdfopt iter:4096 PBKDF2 | ossl_hex)"

# 4. PBKDF2-HMAC-SHA256 iter=1000 32B
cmp_kdf "pbkdf2_sha256_1000" "$(get_val ORACLE_PBKDF2_SHA256_1000)" \
    "$(openssl kdf -keylen 32 -kdfopt digest:SHA256 -kdfopt pass:clef-boundary-pass -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

# 5. PBKDF2-HMAC-SHA384 iter=1000 48B
cmp_kdf "pbkdf2_sha384_1000" "$(get_val ORACLE_PBKDF2_SHA384_1000)" \
    "$(openssl kdf -keylen 48 -kdfopt digest:SHA384 -kdfopt pass:clef-boundary-pass -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

# 6. PBKDF2-HMAC-SHA512 iter=1000 64B & multi-block 80B
cmp_kdf "pbkdf2_sha512_1000" "$(get_val ORACLE_PBKDF2_SHA512_1000)" \
    "$(openssl kdf -keylen 64 -kdfopt digest:SHA512 -kdfopt pass:clef-boundary-pass -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

cmp_kdf "pbkdf2_sha512_80b" "$(get_val ORACLE_PBKDF2_SHA512_80B)" \
    "$(openssl kdf -keylen 80 -kdfopt digest:SHA512 -kdfopt pass:clef-boundary-pass -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

# 7. PBKDF2-HMAC-SHA256 empty password
cmp_kdf "pbkdf2_sha256_emptypw" "$(get_val ORACLE_PBKDF2_SHA256_EMPTYPW)" \
    "$(openssl kdf -keylen 32 -kdfopt digest:SHA256 -kdfopt pass: -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

# 8. PBKDF2-HMAC-SHA512 long (>128B) password (140x 'A')
LONGPW="$(printf 'A%.0s' $(seq 1 140))"
cmp_kdf "pbkdf2_sha512_longpw" "$(get_val ORACLE_PBKDF2_SHA512_LONGPW)" \
    "$(openssl kdf -keylen 64 -kdfopt digest:SHA512 -kdfopt pass:"$LONGPW" -kdfopt salt:0123456789abcdef -kdfopt iter:1000 PBKDF2 | ossl_hex)"

# 9. scrypt Vec 1 (N=16, r=1, p=1, empty pass/salt)
cmp_kdf "scrypt_v1" "$(get_val ORACLE_SCRYPT_V1)" \
    "$(openssl kdf -keylen 64 -kdfopt pass: -kdfopt salt: -kdfopt n:16 -kdfopt r:1 -kdfopt p:1 SCRYPT | ossl_hex)"

# 10. scrypt Vec 2 (N=1024, r=8, p=16)
cmp_kdf "scrypt_v2" "$(get_val ORACLE_SCRYPT_V2)" \
    "$(openssl kdf -keylen 64 -kdfopt pass:password -kdfopt salt:NaCl -kdfopt n:1024 -kdfopt r:8 -kdfopt p:16 SCRYPT | ossl_hex)"

# 11. scrypt Vec 3 (N=16384, r=8, p=1) + RFC 7914 N < 2^(16*r) boundary vectors
cmp_kdf "scrypt_v3" "$(get_val ORACLE_SCRYPT_V3)" \
    "$(openssl kdf -keylen 64 -kdfopt pass:pleaseletmein -kdfopt salt:SodiumChloride -kdfopt n:16384 -kdfopt r:8 -kdfopt p:1 SCRYPT | ossl_hex)"

cmp_kdf "scrypt_r1_n32768" "$(get_val ORACLE_SCRYPT_R1_N32768)" \
    "$(openssl kdf -keylen 32 -kdfopt pass:rfc7914-bound -kdfopt salt:0123456789abcdef -kdfopt n:32768 -kdfopt r:1 -kdfopt p:1 SCRYPT | ossl_hex)"

cmp_kdf "scrypt_r2_n65536" "$(get_val ORACLE_SCRYPT_R2_N65536)" \
    "$(openssl kdf -keylen 32 -kdfopt pass:rfc7914-bound -kdfopt salt:0123456789abcdef -kdfopt n:65536 -kdfopt r:2 -kdfopt p:1 SCRYPT | ossl_hex)"

# 11b. Live OpenSSL 4.1.1 rejection parity for RFC 7914 N >= 2^(16*r) (r=1, N=65536)
ERR_OUT="$TMPDIR/scrypt_rej.err"
if openssl kdf -keylen 32 -kdfopt pass:rfc7914-bound -kdfopt salt:0123456789abcdef -kdfopt n:65536 -kdfopt r:1 -kdfopt p:1 -kdfopt maxmem_bytes:67108864 SCRYPT >/dev/null 2>"$ERR_OUT"; then
    echo "ORACLE_FAIL: scrypt_r1_n65536_rejected (OpenSSL unexpectedly accepted)"
    FAIL=$((FAIL + 1))
elif grep -qiE 'memory limit exceeded|030000AC' "$ERR_OUT"; then
    echo "ORACLE_PASS: scrypt_r1_n65536_rejected ($(tr '\n' ' ' < "$ERR_OUT" | sed 's/[[:space:]]\+/ /g' | cut -c1-120))"
    PASS=$((PASS + 1))
else
    echo "ORACLE_FAIL: scrypt_r1_n65536_rejected (unexpected stderr: $(cat "$ERR_OUT"))"
    FAIL=$((FAIL + 1))
fi

# 12. Argon2id RFC 9106 §5.3 full vector
cmp_kdf "argon2id_rfc9106" "$(get_val ORACLE_ARGON2ID_RFC9106)" \
    "$(openssl kdf -keylen 32 -kdfopt hexpass:0101010101010101010101010101010101010101010101010101010101010101 -kdfopt hexsalt:02020202020202020202020202020202 -kdfopt hexsecret:0303030303030303 -kdfopt hexad:040404040404040404040404 -kdfopt memcost:32 -kdfopt iter:3 -kdfopt lanes:4 ARGON2ID | ossl_hex)"

# 13. Argon2id empty password/secret/ad
cmp_kdf "argon2id_emptypw" "$(get_val ORACLE_ARGON2ID_EMPTYPW)" \
    "$(openssl kdf -keylen 32 -kdfopt pass: -kdfopt hexsalt:02020202020202020202020202020202 -kdfopt memcost:32 -kdfopt iter:3 -kdfopt lanes:4 ARGON2ID | ossl_hex)"

# 14. Argon2id pass+salt no secret/ad
cmp_kdf "argon2id_nosec" "$(get_val ORACLE_ARGON2ID_NOSEC)" \
    "$(openssl kdf -keylen 32 -kdfopt hexpass:0101010101010101010101010101010101010101010101010101010101010101 -kdfopt hexsalt:02020202020202020202020202020202 -kdfopt memcost:32 -kdfopt iter:3 -kdfopt lanes:4 ARGON2ID | ossl_hex)"

# 15. Argon2id multi-address-block + H'(72)
cmp_kdf "argon2id_m1024_72" "$(get_val ORACLE_ARGON2ID_M1024_72)" \
    "$(openssl kdf -keylen 72 -kdfopt pass:clef-argon2id-multi-addr -kdfopt salt:0123456789abcdef -kdfopt memcost:1024 -kdfopt iter:2 -kdfopt lanes:1 ARGON2ID | ossl_hex)"

# 16. Argon2id H'(128) multi-step
cmp_kdf "argon2id_hprime128" "$(get_val ORACLE_ARGON2ID_HPRIME128)" \
    "$(openssl kdf -keylen 128 -kdfopt pass:clef-argon2id-hprime128 -kdfopt salt:fedcba9876543210 -kdfopt memcost:64 -kdfopt iter:2 -kdfopt lanes:2 ARGON2ID | ossl_hex)"

# 17. Argon2id non-divisible m=35 via libcrypto EVP_KDF_derive directly
cmp_kdf "argon2id_m35_libcrypto" "$(get_val ORACLE_ARGON2ID_M35)" \
    "$("$TMPDIR/kdf_oracle" argon2id_m35)"

echo "OPENSSL_ORACLE_SUMMARY: passed=$PASS failed=$FAIL"
[ "$FAIL" -eq 0 ] && [ "$PASS" -eq 21 ]
