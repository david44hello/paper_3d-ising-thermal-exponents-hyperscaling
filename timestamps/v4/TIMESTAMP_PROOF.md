# Cryptographic Timestamp Proof — paper_3d-ising-thermal-exponents-hyperscaling (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-thermal-exponents-hyperscaling (v4)`
- **Proof Package Generated:** `2026-12-22 22:55:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7b54905651483b97ee246a9df39d8c0dde18ceda960d838ecbd1f0ec70510451`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 22:55:27 UTC** (signed by DigiCert, serial `0xD588AC71BF61DA68800F523778D400DB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 22:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_thermal_exponents_hyperscaling_v4.pdf` | 869,196 | `a66c64c9d35b1f147038f7ecbcba6349c5ac7778d2598d380b4e5e6878143abb` |
| `3d_ising_thermal_exponents_hyperscaling_v4_source.zip` | 75,341 | `ef9d0cb7cd7bac4a4a8e7dfc345177c4f4285efb4e06712a14a6d3308bd541ce` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7b54905651483b97ee246a9df39d8c0dde18ceda960d838ecbd1f0ec70510451`) at **`2026-12-22 22:55:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_thermal_exponents_hyperscaling_v4.pdf.tsr` certifies `3d_ising_thermal_exponents_hyperscaling_v4.pdf` (SHA-256 `a66c64c9d35b1f147038f7ecbcba6349c5ac7778d2598d380b4e5e6878143abb`) at **`2026-12-22 22:55:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7b54905651483b97ee246a9df39d8c0dde18ceda960d838ecbd1f0ec70510451`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_thermal_exponents_hyperscaling_v4.pdf.ots` certifies `3d_ising_thermal_exponents_hyperscaling_v4.pdf` (SHA-256 `a66c64c9d35b1f147038f7ecbcba6349c5ac7778d2598d380b4e5e6878143abb`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25546162
- **GitHub:** https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25546162`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-thermal-exponents-hyperscaling`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-thermal-exponents-hyperscaling (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_thermal_exponents_hyperscaling_v4.pdf` and `3d_ising_thermal_exponents_hyperscaling_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
