#!/usr/bin/env bash
# Reproducible Live OpenSSL 4.1.1 Oracle Cross-Check for SafeSSL#24
# Cross-checks Fidelity.Cryptography symmetric modes byte-for-byte against live OpenSSL 4.1.1:
#   AES-256-KW, AES-256-KWP, AES-256-CMAC, AES-192-GCM, AES-128-GCM, AES-256-GCM-SIV,
#   AES-256-CCM, AES-256-XTS (full + CTS), AES-256-CTR, and decrypt-only AES-256-CBC (PKCS#7).
set -euo pipefail

BIN="$(realpath "${1:-/home/hhh/repos/Fidelity.Cryptography/tests/build/Fidelity.Cryptography.SymmetricModesTests}")"
OSSL_VER="$(openssl version)"
echo "OPENSSL_VERSION=$OSSL_VER"
echo "$OSSL_VER" | grep -q "^OpenSSL 4\.1\.1 "

TMPDIR=$(mktemp -d)
trap 'rm -rf "$TMPDIR"' EXIT

# Tiny read-only OpenSSL 4.1.1 EVP oracle helper (test oracle only, compiled in temp dir)
cat > "$TMPDIR/evp_oracle.c" << 'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <openssl/core_names.h>
#include <openssl/params.h>

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_hex(const char *s, unsigned char *out, int max_len) {
    if (strcmp(s, "empty") == 0) return 0;
    size_t n = strlen(s);
    if ((n & 1) != 0 || (int)(n / 2) > max_len) return -1;
    for (size_t i = 0; i < n / 2; i++) {
        int hi = hex_val(s[2*i]), lo = hex_val(s[2*i+1]);
        if (hi < 0 || lo < 0) return -1;
        out[i] = (unsigned char)((hi << 4) | lo);
    }
    return (int)(n / 2);
}

static void print_hex(const unsigned char *buf, int len) {
    for (int i = 0; i < len; i++) printf("%02x", buf[i]);
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "version") == 0) {
        printf("%s\n", OpenSSL_version(OPENSSL_VERSION));
        return 0;
    }
    unsigned char key[64], iv[32], aad[256], pt[512], ct[544], tag[16];

    if (strcmp(argv[1], "kw") == 0 || strcmp(argv[1], "kwp") == 0) {
        const char *alg = (strcmp(argv[1], "kw") == 0) ? "AES-256-WRAP" : "AES-256-WRAP-PAD";
        int klen = parse_hex(argv[2], key, sizeof(key));
        int ptlen = parse_hex(argv[3], pt, sizeof(pt));
        EVP_CIPHER *c = EVP_CIPHER_fetch(NULL, alg, NULL);
        EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
        int l1 = 0, l2 = 0;
        if (!c || !ctx || !EVP_EncryptInit_ex2(ctx, c, key, NULL, NULL) ||
            !EVP_EncryptUpdate(ctx, ct, &l1, pt, ptlen) ||
            !EVP_EncryptFinal_ex(ctx, ct + l1, &l2)) return 1;
        print_hex(ct, l1 + l2);
        printf("\n");
        EVP_CIPHER_CTX_free(ctx); EVP_CIPHER_free(c);
        return 0;
    }

    if (strcmp(argv[1], "gcm192") == 0 || strcmp(argv[1], "gcm128") == 0 || strcmp(argv[1], "gcmsiv") == 0) {
        const char *alg = (strcmp(argv[1], "gcm192") == 0) ? "AES-192-GCM"
                        : (strcmp(argv[1], "gcm128") == 0) ? "AES-128-GCM" : "AES-256-GCM-SIV";
        int klen = parse_hex(argv[2], key, sizeof(key));
        int ivlen = parse_hex(argv[3], iv, sizeof(iv));
        int aadlen = parse_hex(argv[4], aad, sizeof(aad));
        int ptlen = parse_hex(argv[5], pt, sizeof(pt));
        (void)klen;
        EVP_CIPHER *c = EVP_CIPHER_fetch(NULL, alg, NULL);
        EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
        int l1 = 0, l2 = 0, lt = 0;
        if (!c || !ctx || !EVP_EncryptInit_ex2(ctx, c, NULL, NULL, NULL)) return 1;
        if (strcmp(argv[1], "gcmsiv") != 0) {
            if (!EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_IVLEN, ivlen, NULL)) return 1;
        }
        if (!EVP_EncryptInit_ex2(ctx, NULL, key, iv, NULL)) return 1;
        if (aadlen > 0 && !EVP_EncryptUpdate(ctx, NULL, &lt, aad, aadlen)) return 1;
        if (!EVP_EncryptUpdate(ctx, ct, &l1, pt, ptlen)) return 1;
        if (!EVP_EncryptFinal_ex(ctx, ct + l1, &l2)) return 1;
        if (!EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, 16, tag)) return 1;
        print_hex(ct, l1 + l2);
        printf(":");
        print_hex(tag, 16);
        printf("\n");
        EVP_CIPHER_CTX_free(ctx); EVP_CIPHER_free(c);
        return 0;
    }

    if (strcmp(argv[1], "ccm") == 0) {
        int taglen = atoi(argv[2]);
        int klen = parse_hex(argv[3], key, sizeof(key));
        int ivlen = parse_hex(argv[4], iv, sizeof(iv));
        int aadlen = parse_hex(argv[5], aad, sizeof(aad));
        int ptlen = parse_hex(argv[6], pt, sizeof(pt));
        (void)klen;
        EVP_CIPHER *c = EVP_CIPHER_fetch(NULL, "AES-256-CCM", NULL);
        EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
        int l1 = 0, l2 = 0, lt = 0;
        if (!c || !ctx || !EVP_EncryptInit_ex2(ctx, c, NULL, NULL, NULL)) return 1;
        if (!EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_IVLEN, ivlen, NULL)) return 1;
        if (!EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, taglen, NULL)) return 1;
        if (!EVP_EncryptInit_ex2(ctx, NULL, key, iv, NULL)) return 1;
        if (!EVP_EncryptUpdate(ctx, NULL, &lt, NULL, ptlen)) return 1;
        if (aadlen > 0 && !EVP_EncryptUpdate(ctx, NULL, &lt, aad, aadlen)) return 1;
        if (!EVP_EncryptUpdate(ctx, ct, &l1, pt, ptlen)) return 1;
        if (!EVP_EncryptFinal_ex(ctx, ct + l1, &l2)) return 1;
        if (!EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, taglen, tag)) return 1;
        print_hex(ct, l1 + l2);
        printf(":");
        print_hex(tag, taglen);
        printf("\n");
        EVP_CIPHER_CTX_free(ctx); EVP_CIPHER_free(c);
        return 0;
    }

    if (strcmp(argv[1], "xts") == 0 || strcmp(argv[1], "ctr") == 0 || strcmp(argv[1], "cbc-enc") == 0) {
        const char *alg = (strcmp(argv[1], "xts") == 0) ? "AES-256-XTS"
                        : (strcmp(argv[1], "ctr") == 0) ? "AES-256-CTR" : "AES-256-CBC";
        int klen = parse_hex(argv[2], key, sizeof(key));
        int ivlen = parse_hex(argv[3], iv, sizeof(iv));
        int ptlen = parse_hex(argv[4], pt, sizeof(pt));
        (void)klen; (void)ivlen;
        EVP_CIPHER *c = EVP_CIPHER_fetch(NULL, alg, NULL);
        EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
        int l1 = 0, l2 = 0;
        if (!c || !ctx || !EVP_EncryptInit_ex2(ctx, c, key, iv, NULL) ||
            !EVP_EncryptUpdate(ctx, ct, &l1, pt, ptlen) ||
            !EVP_EncryptFinal_ex(ctx, ct + l1, &l2)) return 1;
        print_hex(ct, l1 + l2);
        printf("\n");
        EVP_CIPHER_CTX_free(ctx); EVP_CIPHER_free(c);
        return 0;
    }
    return 2;
}
EOF
cc -O2 "$TMPDIR/evp_oracle.c" -lcrypto -o "$TMPDIR/evp_oracle"
LIBCRYPTO_VER="$("$TMPDIR/evp_oracle" version)"
echo "LIBCRYPTO_VERSION=$LIBCRYPTO_VER"
echo "$LIBCRYPTO_VER" | grep -q "^OpenSSL 4\.1\.1 "

check_eq() {
    local label="$1"
    local got="$2"
    local exp="$3"
    if [ -z "$got" ] || [ -z "$exp" ]; then
        echo "EMPTY_OUTPUT [$label]: got='$got' exp='$exp'" >&2
        exit 1
    fi
    if [ "$got" != "$exp" ]; then
        echo "MISMATCH [$label]: got=$got exp=$exp" >&2
        exit 1
    fi
    echo "MATCH [$label]: $got"
}

hex_to_bin() { perl -e 'print pack("H*", $ARGV[0])' "$1"; }

K32=000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
K24=feffe9928665731c6d6a8f9467308308feffe9928665731c
K16=feffe9928665731c6d6a8f9467308308
K64=27182818284590452353602874713526624977572470936999595749669676273141592653589793238462643383279502884197169399375105820974944592
IV12=cafebabefacedbaddecaf888
IV16=00faac24c1585ef15a43d87500000001
AAD=feedfacedeadbeeffeedfacedeadbeefabaddad2
PT32=00112233445566778899aabbccddeeff000102030405060708090a0b0c0d0e0f
PT20=c37b7e6492584340bed12207808941155068f738
PT5=68656c6c6f

run_check() {
    local label="$1"
    local got_cmd="$2"
    local exp_cmd="$3"
    local got exp
    got=$(eval "$got_cmd") || { echo "CANDIDATE_FAILED [$label]" >&2; exit 1; }
    exp=$(eval "$exp_cmd") || { echo "ORACLE_FAILED [$label]" >&2; exit 1; }
    check_eq "$label" "$got" "$exp"
}

# 1-2. AES-256-KW (16B & 32B)
run_check "aes256_kw_16b" "\"$BIN\" --kw \"$K32\" 00112233445566778899aabbccddeeff" "\"$TMPDIR/evp_oracle\" kw \"$K32\" 00112233445566778899aabbccddeeff"
run_check "aes256_kw_32b" "\"$BIN\" --kw \"$K32\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" kw \"$K32\" \"$PT32\""

# 3-4. AES-256-KWP (single-block 5B & multi-block 20B)
run_check "aes256_kwp_5b_n1" "\"$BIN\" --kwp \"$K32\" \"$PT5\"" "\"$TMPDIR/evp_oracle\" kwp \"$K32\" \"$PT5\""
run_check "aes256_kwp_20b_multi" "\"$BIN\" --kwp \"$K32\" \"$PT20\"" "\"$TMPDIR/evp_oracle\" kwp \"$K32\" \"$PT20\""

# 5-7. AES-256-CMAC (empty, 16B complete, 20B incomplete) via openssl mac CMAC
run_check "aes256_cmac_empty" "\"$BIN\" --cmac \"$K32\" empty" "printf '' | openssl mac -cipher AES-256-CBC -macopt hexkey:$K32 CMAC | tr 'A-F' 'a-f'"
run_check "aes256_cmac_16b" "\"$BIN\" --cmac \"$K32\" 00112233445566778899aabbccddeeff" "hex_to_bin 00112233445566778899aabbccddeeff | openssl mac -cipher AES-256-CBC -macopt hexkey:$K32 CMAC | tr 'A-F' 'a-f'"
run_check "aes256_cmac_20b" "\"$BIN\" --cmac \"$K32\" \"$PT20\"" "hex_to_bin \"$PT20\" | openssl mac -cipher AES-256-CBC -macopt hexkey:$K32 CMAC | tr 'A-F' 'a-f'"

# 8-10. AES-192-GCM (12B IV & 16B non-standard IV) & AES-128-GCM
run_check "aes192_gcm" "\"$BIN\" --gcm192 \"$K24\" \"$IV12\" \"$AAD\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" gcm192 \"$K24\" \"$IV12\" \"$AAD\" \"$PT32\""
run_check "aes192_gcm_iv16" "\"$BIN\" --gcm192 \"$K24\" \"$IV16\" \"$AAD\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" gcm192 \"$K24\" \"$IV16\" \"$AAD\" \"$PT32\""
run_check "aes128_gcm" "\"$BIN\" --gcm128 \"$K16\" \"$IV12\" \"$AAD\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" gcm128 \"$K16\" \"$IV12\" \"$AAD\" \"$PT32\""

# 11-12. AES-256-GCM-SIV (empty + AAD/PT multi-block)
run_check "aes256_gcm_siv_empty" "\"$BIN\" --gcmsiv \"$K32\" \"$IV12\" empty empty" "\"$TMPDIR/evp_oracle\" gcmsiv \"$K32\" \"$IV12\" empty empty"
run_check "aes256_gcm_siv_aad_pt32" "\"$BIN\" --gcmsiv \"$K32\" \"$IV12\" \"$AAD\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" gcmsiv \"$K32\" \"$IV12\" \"$AAD\" \"$PT32\""

# 13-14. AES-256-CCM (7B nonce M=16, 13B nonce M=8)
run_check "aes256_ccm_n7_t16" "\"$BIN\" --ccm 16 \"$K32\" a544218dadd3c1 \"$AAD\" \"$PT20\"" "\"$TMPDIR/evp_oracle\" ccm 16 \"$K32\" a544218dadd3c1 \"$AAD\" \"$PT20\""
run_check "aes256_ccm_n13_t8" "\"$BIN\" --ccm 8 \"$K32\" daf54faef6e4fc7867624b76f2 \"$AAD\" \"$PT20\"" "\"$TMPDIR/evp_oracle\" ccm 8 \"$K32\" daf54faef6e4fc7867624b76f2 \"$AAD\" \"$PT20\""

# 15-16. AES-256-XTS (32B full blocks + 17B CTS)
run_check "aes256_xts_32b" "\"$BIN\" --xts \"$K64\" \"$IV16\" \"$PT32\"" "\"$TMPDIR/evp_oracle\" xts \"$K64\" \"$IV16\" \"$PT32\""
run_check "aes256_xts_17b_cts" "\"$BIN\" --xts \"$K64\" 00000000000000000000000000000000 000102030405060708090a0b0c0d0e0f10" "\"$TMPDIR/evp_oracle\" xts \"$K64\" 00000000000000000000000000000000 000102030405060708090a0b0c0d0e0f10"

# 17-18. AES-256-CTR (20B partial-block + 128-bit big-endian counter carry wraparound)
run_check "aes256_ctr_20b" "\"$BIN\" --ctr \"$K32\" \"$IV16\" \"$PT20\"" "\"$TMPDIR/evp_oracle\" ctr \"$K32\" \"$IV16\" \"$PT20\""
ZERO32=0000000000000000000000000000000000000000000000000000000000000000
run_check "aes256_ctr_128bit_wrap" "\"$BIN\" --ctr \"$K32\" ffffffffffffffffffffffffffffffff \"$ZERO32\"" "\"$TMPDIR/evp_oracle\" ctr \"$K32\" ffffffffffffffffffffffffffffffff \"$ZERO32\""

# 19-20. Decrypt-Only AES-256-CBC (OpenSSL 4.1.1 encrypts with PKCS#7 -> Fidelity.Cryptography decrypts & unpads!)
CBC_CT5=$("$TMPDIR/evp_oracle" cbc-enc "$K32" "$IV16" "$PT5")
echo "ORACLE_CBC_CT_HEX [aes256_cbc_pkcs7_5b]: $CBC_CT5"
run_check "aes256_cbc_pkcs7_5b" "\"$BIN\" --cbc-dec \"$K32\" \"$IV16\" \"$CBC_CT5\"" "printf '%s\n' \"$PT5\""
CBC_CT32=$("$TMPDIR/evp_oracle" cbc-enc "$K32" "$IV16" "$PT32")
echo "ORACLE_CBC_CT_HEX [aes256_cbc_pkcs7_32b_fullpad]: $CBC_CT32"
run_check "aes256_cbc_pkcs7_32b_fullpad" "\"$BIN\" --cbc-dec \"$K32\" \"$IV16\" \"$CBC_CT32\"" "printf '%s\n' \"$PT32\""

echo "ALL_20_OPENSSL_411_SYMMETRIC_ORACLE_CHECKS_PASSED"
