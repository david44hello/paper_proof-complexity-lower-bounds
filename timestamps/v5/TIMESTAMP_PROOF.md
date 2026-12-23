# Cryptographic Timestamp Proof — paper_proof-complexity-lower-bounds (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-complexity-lower-bounds (v5)`
- **Proof Package Generated:** `2026-12-23 04:36:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6eb6a8887ec836eb7cf2031cf592da7354170684ccd5ade3bb49c52a2fcaa8db`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:36:11 UTC** (signed by DigiCert, serial `0xA55D7C416DFD8D7416DF60F49E231ABC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981278 at 2026-12-23 05:17:26 UTC** (block hash `00000000000000000000fa8569830c80f5a9576937aa51423db8300709f15408`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf` | 659,948 | `ba5c9f24bf06599f718f678ba0a60310432db828ee63e70610f8d56047c65a5d` |
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.tex` | 114,190 | `c1a3573a5e53d4be4dd73744f5131b439f5203221fd5dfc43f28b4fa4b7e9ac0` |
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_source.zip` | 45,274 | `1c9f8d3d39337a9cedca0f758d0cf1ed9468f1c150e861a772934f541336e18b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6eb6a8887ec836eb7cf2031cf592da7354170684ccd5ade3bb49c52a2fcaa8db`) at **`2026-12-23 04:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf.tsr` certifies `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf` (SHA-256 `ba5c9f24bf06599f718f678ba0a60310432db828ee63e70610f8d56047c65a5d`) at **`2026-12-23 04:36:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6eb6a8887ec836eb7cf2031cf592da7354170684ccd5ade3bb49c52a2fcaa8db`) — **Confirmed in Bitcoin block #981278 at `2026-12-23 05:17:26 UTC`** (block `00000000000000000000fa8569830c80f5a9576937aa51423db8300709f15408`).
- **OpenTimestamps (`.ots`):** `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf.ots` certifies `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf` (SHA-256 `ba5c9f24bf06599f718f678ba0a60310432db828ee63e70610f8d56047c65a5d`) — **Confirmed in Bitcoin block #981278 at `2026-12-23 05:17:26 UTC`** (block `00000000000000000000fa8569830c80f5a9576937aa51423db8300709f15408`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551812
- **GitHub:** https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551812`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_proof-complexity-lower-bounds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf` and `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
