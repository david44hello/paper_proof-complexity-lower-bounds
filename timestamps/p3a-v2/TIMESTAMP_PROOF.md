# Cryptographic Timestamp Proof — paper_proof-complexity-lower-bounds (p3a-v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_proof-complexity-lower-bounds (p3a-v2)`
- **Proof Package Generated:** `2026-12-23 15:41:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `62c18789feca9e7e402dee24028bfb5e675e1e4c04273e4a09429c125d0748f9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:41:15 UTC** (signed by DigiCert, serial `0x09C1A03C0F56ECF791089948D8C05CA6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:41 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf` | 554,593 | `359fab70981889f035f19a4d442ba00d936b83ebbe7697bcd0de1433136abe80` |
| `Goel_schmudgen_degree2_putinar_unbounded_v2_source.zip` | 32,848 | `d250277a5616b42526e7876f156e285d782dc942bdb6093a5da20e0c087bef5f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `62c18789feca9e7e402dee24028bfb5e675e1e4c04273e4a09429c125d0748f9`) at **`2026-12-23 15:41:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf.tsr` certifies `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf` (SHA-256 `359fab70981889f035f19a4d442ba00d936b83ebbe7697bcd0de1433136abe80`) at **`2026-12-23 15:41:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `62c18789feca9e7e402dee24028bfb5e675e1e4c04273e4a09429c125d0748f9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf.ots` certifies `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf` (SHA-256 `359fab70981889f035f19a4d442ba00d936b83ebbe7697bcd0de1433136abe80`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:41 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf` and `Goel_schmudgen_degree2_putinar_unbounded_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
