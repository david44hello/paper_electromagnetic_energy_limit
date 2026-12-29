# Hillas's (1984) Criterion Becomes an Exact Law: The Highest Energy That Electromagnetic Fields Can Give a Particle

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/RDLLV.HDLPQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25734856  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25610941  
**Hexagon Math:** https://hexagonmath.org/2612.07695

## Abstract

For forty years, possible sources of the most energetic cosmic rays have been judged by the criterion of Hillas (1984): the orbit of the particle must fit into the source. We know of no proof of such a limit for general fields, and a second form of it, which contains the speed of the plasma, is about 100 times lower for young supernova remnants. We prove a bound that is exact in the limit of small rest energy. In a region of any shape and of diameter 2R, with magnetic fields up to B and electric fields up to E, a particle with a charge of magnitude q can gain at most the energy qR (cB+2E), times a factor between 1 and 1.057 that depends only on E/(cB). This holds for every rest mass, however the fields vary in space and time. In a ball, solutions of Maxwell's equations bring particles as close to the bound as we like, if their rest energy and their initial energy are small enough. Even a slowly moving plasma can give such particles almost the full qcBR, if its fields change with time and there is enough time. By our estimates four large accelerators reach between 40 and 79 percent of the bound, and the energies reported for particles accelerated in 18 plasmas stay below it.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_electromagnetic_energy_limit/tree/main/lean (the main theorems are checked with lake comparator and nanoda 0.4.32). All numbered results of the paper (Lemma 2.1, Theorems 2.2, 2.4, 2.7 and 2.8, Proposition 2.5 and Corollaries 2.3, 2.6 and 2.9; Theorem 1.1 of version 3 collects Theorems 2.2 and 2.4 and Proposition 2.5) and Remark (e) after Theorem 2.2 are proved in Lean, with no step of this paper and no result of the literature assumed. They are stated as 18 theorems and use only Lean's three standard axioms. The conditions are those of the paper: a particle with a charge of size q > 0 and a rest mass m ≥ 0 moves under the Lorentz force and any drag against its motion and stays in a region of diameter 2R, its position and momentum are absolutely continuous, and the fields at its place are at most B > 0 and E > 0 in size at almost every time. The factors 1.012 and 1.057 of Proposition 2.5 are proved inside Lean, without the computation of Appendix A. In Theorem 2.4 the momentum of a particle without drag comes as close as we like to K(β) q B R, and its energy as close to K(β) q c B R in the limit of small rest energy. In Theorem 2.7 the electric field is steady, continuous and at most E in size everywhere in a convex region, and its integral along every closed curve is zero. Not formalized: that this integral is zero for steady fields that obey Faraday's law, the form 2qVBR of this limit for an ideal plasma of speed V, that a plasma comes as close to the limit for E = cB (Lean has E < cB, as in Theorem 2.4), Remarks (a) to (d) after Theorem 2.2 and the numerical example in Remark (e), that S is concave (Section 2.2), the bounds by hand 1.201 and 1.323 (Proposition 2.5 and Appendix B.3), the computation of Appendix A, the energy of the simple field with a rest mass and the limit for B = 0 with the number 2.1133 after Proposition 2.5, the remarks after Theorem 2.7, the remark on a changing bound of the electric field in the proof of Theorem 2.8, the remark behind Open Question 4.1 (the limits for very light and very heavy particles), the values of K in Table 1, and all estimates for machines and plasmas, the data on particles and the simulations (Sections 1, 3 and 4), among them the 40 to 79 percent and the 18 plasmas of the abstract.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000155&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_electromagnetic_energy_limit/

## Contents

- `paper/electromagnetic_energy_limit_v3.pdf`: the paper (v3, 23 pages).
- `paper/electromagnetic_energy_limit_v3.tex`: its LaTeX source.
- `paper/figures/figure_limit.pdf, paper/figures/figure_plane.pdf, paper/figures/figure_paths.pdf, paper/figures/figure_chord.pdf, paper/figures/figure_shares.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 19:35:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981470** (`2026-12-24 20:16:43 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 21:25:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981474** (`2026-12-24 21:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_electromagnetic_energy_limit/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 01:45:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
