# An Exact Law Caps the Energy That Electric and Magnetic Fields Can Give a Particle, from Lab to Cosmos

Lean 4 proofs of all numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25610941](https://doi.org/10.5281/zenodo.25610941)).

How much energy can a particle gain from electric and magnetic fields in a region of given size? For forty years sources of cosmic rays have been judged by an estimate of Hillas: the orbit of the particle must fit into the source. The paper proves an exact limit. Let the region have the diameter $`2R`$, the magnetic field at most the size $`B>0`$ and the electric field at most the size $`E>0`$, with any dependence on space and time. A particle whose charge has the size $`q>0`$ gains there at most the energy

```math
K(\beta)\,qcBR,\qquad \beta=\frac{E}{cB},\qquad 1+2\beta\le K(\beta)\le1.057\,(1+2\beta).
```

The constant $`K(\beta)`$ comes from one ordinary differential equation. For $`\beta\le1`$ the factor 1.057 can be replaced by 1.012.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/HillasLimit/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible. The particle has a rest mass $`m\ge0`$ and moves under the Lorentz force and any drag against its motion. $`W`$ is its kinetic energy.

1. **The constant (Lemma 2.1 and Proposition 2.5).** For every $`\beta>0`$ the differential equation has exactly one weight. $`K(\beta)`$ does not fall and $`K(\beta)/\beta`$ does not rise when $`\beta`$ grows, and the bounds above hold.
2. **The limit (Theorem 2.2, with Remark (e)).** $`W(t_1)\le W(t_0)+K(\beta)\,qcBR`$. If the particle was at rest at some time in between, $`W(t_1)\le K(\beta)\,qcBR`$. With a rest mass $`m>0`$ the same holds with a smaller constant, which depends on an upper bound of $`\gamma`$.
3. **What a region can hold (Corollaries 2.3 and 2.6).** $`W(t_1)\le K(\beta)\,qcBR`$ also holds, whatever $`W(t_0)`$ is, if the path is longer than $`6R`$, and for every path if $`W(t_0)`$ is small, with three explicit conditions.
4. **Sharpness (Theorem 2.4).** In a ball of radius $`R`$ there are a uniform constant magnetic field and a smooth electric field, uniform in space, that obey Maxwell's equations without charge and bring the momentum of a particle without drag as close to $`K(\beta)\,qBR`$ as we like. Its energy is then at least $`(1-\varepsilon)K(\beta)\,qcBR-mc^2`$. So in the limit of small rest energy the constant cannot be lowered. For $`E<cB`$ these are the fields of an ideally conducting plasma that moves as a whole.
5. **Steady fields (Theorem 2.7).** On a convex region, an electric field that is steady and continuous, at most $`E`$ in size, and has the integral zero along every closed curve gives at most $`qE\,|x(t_1)-x(t_0)|\le2qER`$. If the region contains two points at the distance $`2R`$, a uniform field reaches $`2qER`$, from rest, without magnetic field and drag.
6. **Time (Theorem 2.8).** $`W(t_1)-W(t_0)\le qEc\,(t_1-t_0)`$. For $`m=0`$ and no drag this is reached in a ball of radius $`R`$, from positive energies at the start, until the energy is $`\sqrt{1+\beta^2}\,qcBR`$, and with another field until the gain is $`2qER`$.
7. **Moving sources (Corollary 2.9).** The limit for the total energy that an observer finds for whom the region moves, and that it cannot be lowered in the limit of small rest energy and small energy at the start.

No result of others is assumed. The bounds 1.012 and 1.057 are proved inside Lean, without any computation outside.

The guide in the [`lean` folder](lean/README.md) explains the definitions, lists what is not formalized, and says where a proof takes another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
