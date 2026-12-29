# Cryptographic Timestamp Proof — paper_electromagnetic_energy_limit (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_electromagnetic_energy_limit (v3)`
- **Proof Package Generated:** `2026-12-29 01:45:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3f9f54dee53452d8ad3cf5ac237ce225be0e453fa7b8eedf1369f9fcad023e39`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 01:45:27 UTC** (signed by DigiCert, serial `0x8AE69F4B8132D2FB56E3F26B110814A4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 01:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `electromagnetic_energy_limit_v3.pdf` | 626,658 | `875b9165ab92d7f924dc50696bf5092adf38b531036e43e2a5bf8e72c9f5e132` |
| `electromagnetic_energy_limit_v3.tex` | 94,006 | `6f9d7714746e434c483dd389d695b22a0e4eddcbc42d19aae4881e1ce44bfcca` |
| `electromagnetic_energy_limit_v3_source.zip` | 180,303 | `400ecd038d5fad5dd60036ea5d2678bf66ac1fd9365f18caed9c7ebcc4c390d2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3f9f54dee53452d8ad3cf5ac237ce225be0e453fa7b8eedf1369f9fcad023e39`) at **`2026-12-29 01:45:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `electromagnetic_energy_limit_v3.pdf.tsr` certifies `electromagnetic_energy_limit_v3.pdf` (SHA-256 `875b9165ab92d7f924dc50696bf5092adf38b531036e43e2a5bf8e72c9f5e132`) at **`2026-12-29 01:45:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3f9f54dee53452d8ad3cf5ac237ce225be0e453fa7b8eedf1369f9fcad023e39`) — **Pending Bitcoin confirmation — submitted 2026-12-29 01:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `electromagnetic_energy_limit_v3.pdf.ots` certifies `electromagnetic_energy_limit_v3.pdf` (SHA-256 `875b9165ab92d7f924dc50696bf5092adf38b531036e43e2a5bf8e72c9f5e132`) — **Pending Bitcoin confirmation — submitted 2026-12-29 01:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25734856
- **GitHub:** https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25734856`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_electromagnetic_energy_limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_electromagnetic_energy_limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `electromagnetic_energy_limit_v3.pdf` and `electromagnetic_energy_limit_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
