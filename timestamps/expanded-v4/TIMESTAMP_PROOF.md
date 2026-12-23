# Cryptographic Timestamp Proof — paper_proof-complexity-lower-bounds (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-complexity-lower-bounds (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 18:52:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8f55ccff5e117a6cfc6e2b43759529033b09e8fb3ce513a858f1f77fba22143d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 18:52:05 UTC** (signed by DigiCert, serial `0x8FADDED076D46175F50D192DCBD2DB24`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 18:52 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf` | 830,724 | `b38d82ee1c43ee9b26286954b63ce5eb71918ef1008c027812c309bbe0ff4b49` |
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.tex` | 178,551 | `37c8614c17fd51f29eb64250aa95a9031f72ffb8c1dae370728cfc7b87e937a5` |
| `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_source.zip` | 67,514 | `dec56fbac74fcd677652b9bb674aa3f8796aa30da10bf5e414dc8197d65a41b5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8f55ccff5e117a6cfc6e2b43759529033b09e8fb3ce513a858f1f77fba22143d`) at **`2026-12-23 18:52:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf.tsr` certifies `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf` (SHA-256 `b38d82ee1c43ee9b26286954b63ce5eb71918ef1008c027812c309bbe0ff4b49`) at **`2026-12-23 18:52:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8f55ccff5e117a6cfc6e2b43759529033b09e8fb3ce513a858f1f77fba22143d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf.ots` certifies `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf` (SHA-256 `b38d82ee1c43ee9b26286954b63ce5eb71918ef1008c027812c309bbe0ff4b49`) — **Pending Bitcoin confirmation — submitted 2026-12-23 18:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25577638
- **GitHub:** https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/expanded-v4
- **Wayback Machine** (`https://zenodo.org/records/25577638`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/expanded-v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_proof-complexity-lower-bounds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_proof-complexity-lower-bounds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf` and `Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
