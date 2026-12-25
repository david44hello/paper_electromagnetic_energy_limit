<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000155](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000155&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_electromagnetic_energy_limit/
<!-- LIVE-LINKS-END -->

# An Exact Law Caps the Energy That Electric and Magnetic Fields Can Give a Particle, from Lab to Cosmos: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_electromagnetic_energy_limit).

Theorem numbers as in version 1 of the paper.

**Proved.** All numbered results of the paper: Lemma 2.1, Theorems 2.2, 2.4, 2.7 and 2.8, Proposition 2.5 and Corollaries 2.3, 2.6 and 2.9. Also Remark (e) after Theorem 2.2, without its numerical example. No result of others is assumed, and no step of the paper is a hypothesis.

**The conditions** are those of the paper. The particle has a charge of the size `q > 0` and a rest mass `m ≥ 0`, and it moves under the Lorentz force and any drag against its motion. It stays in a region of diameter `2R` (H1), the fields at its place have the bounds `B > 0` and `E > 0` at almost every time (H2), and position and momentum are absolutely continuous (H3). For Theorem 2.7 the region is convex, and the electric field is steady, continuous and at most `E` in size everywhere in it, with integral zero along every closed curve. In Theorem 2.4 a particle without drag comes as close to the momentum `K(β) q B R` as we like. For the energy this is so in the limit of small rest energy.

**The constants 1.012 and 1.057** in Proposition 2.5 are proved inside Lean, with whole numbers and without any computation outside. The computation in Appendix A of the paper is not needed for this.

**Not in Lean.** The numbers from data and simulations (Sections 1 and 3), the bounds by hand 1.201 and 1.323 in the proof of Proposition 2.5, the computation of Appendix A, Remarks (a) to (d) after Theorem 2.2, the case `B = 0`, and the other remarks in the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper, and lists what is not formalized.

`RegistryChallenge.lean` is the one file with open proofs. It states the 18 compared theorems, with all definitions, for an independent check with `lake comparator`, which runs `nanoda` as a second kernel.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 21 distinct declarations across 21 mapped rows (9 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 37 files with about 8,800 lines.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
