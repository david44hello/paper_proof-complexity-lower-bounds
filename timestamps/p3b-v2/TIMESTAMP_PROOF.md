# Cryptographic Timestamp Proof — paper_proof-complexity-lower-bounds (p3b-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-complexity-lower-bounds (p3b-v2)`
- **Proof Package Generated:** `2026-12-23 15:40:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fa88638bffec3c406c4049470d74ba04d69adfd177b3f4deca157c29bead4881`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:40:37 UTC** (signed by DigiCert, serial `0x51DE8DFEBA0C0DEF1492A44CB55B15FB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981326 at 2026-12-23 16:18:15 UTC** (block hash `00000000000000000000d362d6748ed3f88e9c943526f8f3ab5604e5b5723f74`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_quantum_correlations_sos_degree_regimes_v2.pdf` | 474,536 | `d90780117b07399a1f9c0f4268887490a3bda2c78db2b940377ae2bd442d5d7f` |
| `Goel_quantum_correlations_sos_degree_regimes_v2_source.zip` | 21,084 | `7b758c6a904fc46fedd17df43854ad29d5c0da5174e688106f5bf9ebd1fb6566` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fa88638bffec3c406c4049470d74ba04d69adfd177b3f4deca157c29bead4881`) at **`2026-12-23 15:40:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_quantum_correlations_sos_degree_regimes_v2.pdf.tsr` certifies `Goel_quantum_correlations_sos_degree_regimes_v2.pdf` (SHA-256 `d90780117b07399a1f9c0f4268887490a3bda2c78db2b940377ae2bd442d5d7f`) at **`2026-12-23 15:40:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fa88638bffec3c406c4049470d74ba04d69adfd177b3f4deca157c29bead4881`) — **Confirmed in Bitcoin block #981326 at `2026-12-23 16:18:15 UTC`** (block `00000000000000000000d362d6748ed3f88e9c943526f8f3ab5604e5b5723f74`).
- **OpenTimestamps (`.ots`):** `Goel_quantum_correlations_sos_degree_regimes_v2.pdf.ots` certifies `Goel_quantum_correlations_sos_degree_regimes_v2.pdf` (SHA-256 `d90780117b07399a1f9c0f4268887490a3bda2c78db2b940377ae2bd442d5d7f`) — **Confirmed in Bitcoin block #981326 at `2026-12-23 16:18:15 UTC`** (block `00000000000000000000d362d6748ed3f88e9c943526f8f3ab5604e5b5723f74`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_quantum_correlations_sos_degree_regimes_v2.pdf` and `Goel_quantum_correlations_sos_degree_regimes_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
