# Cryptographic Timestamp Proof — paper_electromagnetic_energy_limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_electromagnetic_energy_limit (v1)`
- **Proof Package Generated:** `2026-12-24 19:35:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `aff543073998e902eaf0ef842db8bc427602f908aa6547009e52f6e3ef3668d7`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:35:20 UTC** (signed by DigiCert, serial `0xE0E5DC00D640E0952EE2DE7248E070EF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `electromagnetic_energy_limit_v1.pdf` | 495,840 | `050b50dbd3d7e792364a735bd7d8abe7dd02741c23f9a2a92f42f9cdf994063e` |
| `electromagnetic_energy_limit_v1.tex` | 77,605 | `51623c6e607e96aa73653a92102216938737a986d2de1489ab437fa2052c9d5e` |
| `electromagnetic_energy_limit_v1_source.zip` | 68,881 | `7deed3be320d474429e2faac56c8c22c9ad6c5c0ce5b172f5c1030022b3c923b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `aff543073998e902eaf0ef842db8bc427602f908aa6547009e52f6e3ef3668d7`) at **`2026-12-24 19:35:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `electromagnetic_energy_limit_v1.pdf.tsr` certifies `electromagnetic_energy_limit_v1.pdf` (SHA-256 `050b50dbd3d7e792364a735bd7d8abe7dd02741c23f9a2a92f42f9cdf994063e`) at **`2026-12-24 19:35:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `aff543073998e902eaf0ef842db8bc427602f908aa6547009e52f6e3ef3668d7`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `electromagnetic_energy_limit_v1.pdf.ots` certifies `electromagnetic_energy_limit_v1.pdf` (SHA-256 `050b50dbd3d7e792364a735bd7d8abe7dd02741c23f9a2a92f42f9cdf994063e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610942
- **GitHub:** https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610942`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_electromagnetic_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_electromagnetic_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `electromagnetic_energy_limit_v1.pdf` and `electromagnetic_energy_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
