# Cryptographic Timestamp Proof — paper_electromagnetic_energy_limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_electromagnetic_energy_limit (v2)`
- **Proof Package Generated:** `2026-12-24 21:25:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `bcf9961446c3cb7788b11de7b044f150f1d6baf87cfacb20198011be3bbec6f7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 21:25:22 UTC** (signed by DigiCert, serial `0x676F13152F76023E566946F5A229646A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 21:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `electromagnetic_energy_limit_v2.pdf` | 499,697 | `423908f42a6c08a002f5b49b06be429d4427ea58b3599fc84a1d2b3dcfc513d2` |
| `electromagnetic_energy_limit_v2.tex` | 77,963 | `9d9779b7be43bd1afa47e7bb92e77e16c6d897ca3c78d327a698dad0df14d37f` |
| `electromagnetic_energy_limit_v2_source.zip` | 68,938 | `b225c8582475b4f5fce5fa1895eab2e799c01224edad140ab0a286976b949c24` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `bcf9961446c3cb7788b11de7b044f150f1d6baf87cfacb20198011be3bbec6f7`) at **`2026-12-24 21:25:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `electromagnetic_energy_limit_v2.pdf.tsr` certifies `electromagnetic_energy_limit_v2.pdf` (SHA-256 `423908f42a6c08a002f5b49b06be429d4427ea58b3599fc84a1d2b3dcfc513d2`) at **`2026-12-24 21:25:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `bcf9961446c3cb7788b11de7b044f150f1d6baf87cfacb20198011be3bbec6f7`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `electromagnetic_energy_limit_v2.pdf.ots` certifies `electromagnetic_energy_limit_v2.pdf` (SHA-256 `423908f42a6c08a002f5b49b06be429d4427ea58b3599fc84a1d2b3dcfc513d2`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25614197
- **GitHub:** https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25614197`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_electromagnetic_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_electromagnetic_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `electromagnetic_energy_limit_v2.pdf` and `electromagnetic_energy_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
