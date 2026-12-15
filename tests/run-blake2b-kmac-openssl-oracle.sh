#!/usr/bin/env bash
# Reproducible Live OpenSSL 4.1.1 Oracle Cross-Check for SafeSSL#21
# Verifies Fidelity.Cryptography BLAKE2b (unkeyed 512 + keyed BLAKE2BMAC 32/64) and
# NIST SP 800-185 KMAC128/KMAC256/KMACXOF128/KMACXOF256 byte-for-byte against OpenSSL 4.1.1.
set -euo pipefail

BIN="$(realpath "${1:-/home/hhh/repos/Fidelity.Cryptography/tests/build/Fidelity.Cryptography.Blake3Blake2bKmacTests}")"
OSSL_VER="$(openssl version)"
echo "OPENSSL_VERSION=$OSSL_VER"
echo "$OSSL_VER" | grep -q "^OpenSSL 4\.1\.1 "

check_eq() {
    local label="$1"
    local got="$2"
    local exp="$3"
    if [ "$got" != "$exp" ]; then
        echo "MISMATCH [$label]: got=$got exp=$exp" >&2
        exit 1
    fi
    echo "MATCH [$label]: $got"
}

hex_to_bin() { perl -e 'print pack("H*", $ARGV[0])' "$1"; }

# 1. BLAKE2b-512 unkeyed: empty, "abc", 257-byte pattern (i % 251), 1025-byte pattern
O_B2_EMPTY=$(printf '' | openssl dgst -blake2b512 -r | awk '{print $1}')
G_B2_EMPTY=$("$BIN" --blake2b 64 none empty)
check_eq "blake2b512_empty" "$G_B2_EMPTY" "$O_B2_EMPTY"

O_B2_ABC=$(printf 'abc' | openssl dgst -blake2b512 -r | awk '{print $1}')
G_B2_ABC=$("$BIN" --blake2b 64 none 616263)
check_eq "blake2b512_abc" "$G_B2_ABC" "$O_B2_ABC"

PAT257_H=$(perl -e 'for(0..256){printf "%02x", $_ % 251}')
O_B2_257=$(hex_to_bin "$PAT257_H" | openssl dgst -blake2b512 -r | awk '{print $1}')
G_B2_257=$("$BIN" --blake2b 64 none "$PAT257_H")
check_eq "blake2b512_pat257" "$G_B2_257" "$O_B2_257"

PAT1025_H=$(perl -e 'for(0..1024){printf "%02x", $_ % 251}')
O_B2_1025=$(hex_to_bin "$PAT1025_H" | openssl dgst -blake2b512 -r | awk '{print $1}')
G_B2_1025=$("$BIN" --blake2b 64 none "$PAT1025_H")
check_eq "blake2b512_pat1025" "$G_B2_1025" "$O_B2_1025"

# 2. BLAKE2BMAC keyed: 64-byte key + 64B tag, 64-byte key + 32B tag, 32-byte key + 257B msg + 32B tag
KEY64=$(perl -e 'for(0..63){printf "%02x", $_}')
KEY32=$(perl -e 'for(0..31){printf "%02x", $_}')
O_B2M_64=$(printf 'abc' | openssl mac -macopt hexkey:$KEY64 -macopt size:64 BLAKE2BMAC | tr 'A-F' 'a-f')
G_B2M_64=$("$BIN" --blake2b 64 "$KEY64" 616263)
check_eq "blake2bmac_k64_t64_abc" "$G_B2M_64" "$O_B2M_64"

O_B2M_32=$(printf 'abc' | openssl mac -macopt hexkey:$KEY64 -macopt size:32 BLAKE2BMAC | tr 'A-F' 'a-f')
G_B2M_32=$("$BIN" --blake2b 32 "$KEY64" 616263)
check_eq "blake2bmac_k64_t32_abc" "$G_B2M_32" "$O_B2M_32"

O_B2M_257=$(hex_to_bin "$PAT257_H" | openssl mac -macopt hexkey:$KEY32 -macopt size:32 BLAKE2BMAC | tr 'A-F' 'a-f')
G_B2M_257=$("$BIN" --blake2b 32 "$KEY32" "$PAT257_H")
check_eq "blake2bmac_k32_t32_pat257" "$G_B2M_257" "$O_B2M_257"

O_B2M_EMPTY=$(printf '' | openssl mac -macopt hexkey:$KEY32 -macopt size:32 BLAKE2BMAC | tr 'A-F' 'a-f')
G_B2M_EMPTY=$("$BIN" --blake2b 32 "$KEY32" empty)
check_eq "blake2bmac_k32_t32_empty" "$G_B2M_EMPTY" "$O_B2M_EMPTY"

# 3. KMAC128 / KMAC256 / KMACXOF128 / KMACXOF256 (NIST samples + empty msg + multi-block key/msg/output)
SPKEY=$(perl -e 'for(0..31){printf "%02x", 0x40 + $_}')
TAG_H=$(printf 'My Tagged Application' | od -An -tx1 -v | tr -d ' \n')
EMPTYCUST_H=$(printf 'EmptyMsg' | od -An -tx1 -v | tr -d ' \n')
KEY200=$(perl -e 'for(0..199){printf "%02x", ($_ * 7 + 3) & 255}')
MSG300=$(perl -e 'for(0..299){printf "%02x", ($_ * 13 + 5) & 255}')
MBCUST_H=$(printf 'SafeSSL-M1-MultiBlock' | od -An -tx1 -v | tr -d ' \n')

O_K128_EMPTY=$(printf '' | openssl mac -macopt hexkey:$SPKEY -macopt size:32 KMAC128 | tr 'A-F' 'a-f')
G_K128_EMPTY=$("$BIN" --kmac 128 mac 32 "$SPKEY" none empty)
check_eq "kmac128_empty_msg" "$G_K128_EMPTY" "$O_K128_EMPTY"

O_K256_EMPTY=$(printf '' | openssl mac -macopt hexkey:$SPKEY -macopt custom:"EmptyMsg" -macopt size:64 KMAC256 | tr 'A-F' 'a-f')
G_K256_EMPTY=$("$BIN" --kmac 256 mac 64 "$SPKEY" "$EMPTYCUST_H" empty)
check_eq "kmac256_empty_msg" "$G_K256_EMPTY" "$O_K256_EMPTY"

O_K128_S1=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt size:32 KMAC128 | tr 'A-F' 'a-f')
G_K128_S1=$("$BIN" --kmac 128 mac 32 "$SPKEY" none 00010203)
check_eq "kmac128_s1" "$G_K128_S1" "$O_K128_S1"

O_K128_S2=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt custom:"My Tagged Application" -macopt size:32 KMAC128 | tr 'A-F' 'a-f')
G_K128_S2=$("$BIN" --kmac 128 mac 32 "$SPKEY" "$TAG_H" 00010203)
check_eq "kmac128_s2" "$G_K128_S2" "$O_K128_S2"

O_K128_XOF=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt size:32 -macopt xof:1 KMAC128 | tr 'A-F' 'a-f')
G_K128_XOF=$("$BIN" --kmac 128 xof 32 "$SPKEY" none 00010203)
check_eq "kmacxof128_s1" "$G_K128_XOF" "$O_K128_XOF"

O_K256_S4=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt custom:"My Tagged Application" -macopt size:64 KMAC256 | tr 'A-F' 'a-f')
G_K256_S4=$("$BIN" --kmac 256 mac 64 "$SPKEY" "$TAG_H" 00010203)
check_eq "kmac256_s4" "$G_K256_S4" "$O_K256_S4"

O_K256_XOF=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt custom:"My Tagged Application" -macopt size:64 -macopt xof:1 KMAC256 | tr 'A-F' 'a-f')
G_K256_XOF=$("$BIN" --kmac 256 xof 64 "$SPKEY" "$TAG_H" 00010203)
check_eq "kmacxof256_s4" "$G_K256_XOF" "$O_K256_XOF"

O_K128_MB=$(hex_to_bin "$MSG300" | openssl mac -macopt hexkey:$KEY200 -macopt custom:"SafeSSL-M1-MultiBlock" -macopt size:48 KMAC128 | tr 'A-F' 'a-f')
G_K128_MB=$("$BIN" --kmac 128 mac 48 "$KEY200" "$MBCUST_H" "$MSG300")
check_eq "kmac128_multiblock" "$G_K128_MB" "$O_K128_MB"

O_K256_MB=$(hex_to_bin "$MSG300" | openssl mac -macopt hexkey:$KEY200 -macopt custom:"SafeSSL-M1-MultiBlock" -macopt size:64 KMAC256 | tr 'A-F' 'a-f')
G_K256_MB=$("$BIN" --kmac 256 mac 64 "$KEY200" "$MBCUST_H" "$MSG300")
check_eq "kmac256_multiblock" "$G_K256_MB" "$O_K256_MB"

O_K256_XOF_MB=$(hex_to_bin "$MSG300" | openssl mac -macopt hexkey:$KEY200 -macopt custom:"SafeSSL-M1-MultiBlock" -macopt size:200 -macopt xof:1 KMAC256 | tr 'A-F' 'a-f')
G_K256_XOF_MB=$("$BIN" --kmac 256 xof 200 "$KEY200" "$MBCUST_H" "$MSG300")
check_eq "kmacxof256_multiblock_200b" "$G_K256_XOF_MB" "$O_K256_XOF_MB"

# 19. Exact NIST SP 800-185 §8.4.2 4-byte minimum fixed KMAC output floor
O_K128_MIN4=$(hex_to_bin 00010203 | openssl mac -macopt hexkey:$SPKEY -macopt custom:"My Tagged Application" -macopt size:4 KMAC128 | tr 'A-F' 'a-f')
G_K128_MIN4=$("$BIN" --kmac 128 mac 4 "$SPKEY" "$TAG_H" 00010203)
check_eq "kmac128_min4b_floor" "$G_K128_MIN4" "$O_K128_MIN4"

echo "ALL_19_OPENSSL_411_BLAKE2B_KMAC_ORACLE_CHECKS_PASSED"
