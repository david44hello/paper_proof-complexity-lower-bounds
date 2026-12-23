# Cryptographic Timestamp Proof — paper_proof-complexity-lower-bounds (p3c-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-complexity-lower-bounds (p3c-v2)`
- **Proof Package Generated:** `2026-12-23 04:22:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `885f5a4adc4e4d27610bc0d682284dbaecbeb2708c4c81715aa7f473fff58f0c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:22:09 UTC** (signed by DigiCert, serial `0x625188CAF1F1EC56A0D8DCBE5C3C6565`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:22 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf` | 579,085 | `501836f7b0699a03596ac8e7c1b67fca709e724139039c714fef247c0432d3cb` |
| `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2.tex` | 65,904 | `596fac65764abfd16169013296700ea3d73d33f31f53d24a671d6af01c392401` |
| `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_source.zip` | 30,022 | `cffb3626c13549569ad5b39ffbc96fee99a344f90f50d643abcf71ee8d3ac2cf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `885f5a4adc4e4d27610bc0d682284dbaecbeb2708c4c81715aa7f473fff58f0c`) at **`2026-12-23 04:22:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf.tsr` certifies `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf` (SHA-256 `501836f7b0699a03596ac8e7c1b67fca709e724139039c714fef247c0432d3cb`) at **`2026-12-23 04:22:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `885f5a4adc4e4d27610bc0d682284dbaecbeb2708c4c81715aa7f473fff58f0c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf.ots` certifies `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf` (SHA-256 `501836f7b0699a03596ac8e7c1b67fca709e724139039c714fef247c0432d3cb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:22 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551585
- **GitHub:** https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/p3c-v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551585`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/p3c-v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf` and `Goel_dynamic_nc_proofs_rich_gate_frege_space_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
