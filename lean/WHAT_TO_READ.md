# What to read

## The short way

1. `HillasLimit/Paper/Main.lean` holds the compared theorems, in the order of the paper except for the parts of Remark (e) and Corollary 2.6.
2. `HillasLimit/Defs/Main.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

The proofs are in `HillasLimit/Proofs/`. All numbers are those of version 1 of the paper.

The comments above the compared theorems name the conditions. The signs of the general quantities (`q`, `c`, `B₀` and `E₀` positive, `m ≥ 0`, and `R > 0` in the examples) stand once, at the head of the results. The Lean statements and definitions give the exact and complete hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean |
| --- | --- |
| Space, the vector product | `Space`, three real coordinates with the usual length, and `cross` |
| `γ`, velocity and momentum, `m ≥ 0` | `lorentzFactor`, `IsVelocity`. For `m > 0` the speed is below `c` and `p = γ m v`. For `m = 0` the speed is `c`, and `v = c p/abs(p)` where `p ≠ 0`. "At rest" always means `p = 0` |
| The kinetic energy `W` | `kineticEnergy`: `(γ - 1) m c²` for `m > 0`, `abs(p) c` for `m = 0` |
| (H1) | `StaysWithin`: the path lies in a set of points no two of which are farther apart than `2R` |
| (H2) | `FieldsBounded`: at almost every time, at the place of the particle |
| (H3) and the equation of motion (2.1) | `IsMotion`: `x` and `p` are absolutely continuous, `x' = v` and `p' = q (E + v × B) - λ v` at almost every time, with any `λ ≥ 0` |
| `S` as a function of `y`, equation (2.2) | `slope`, a closed formula, continued by constants on both sides. `slope_of_angle` connects it with (2.2) |
| The weight `y` of Lemma 2.1, equation (2.4) | `IsWeight` with `θ = 1`. Remark (e) uses the same with `S/θ` |
| `ψ_T` and `K(β) = 2β/sin ψ_T` | `endAngle` and `limitConstant`. `endAngle` is the infimum of the set of all end angles, which has exactly one element (`lemma_2_1`, `remark_e_weight`). `massConstant θ` is `K_θ` |
| Maxwell's equations | `MaxwellEquations`, for fields that are differentiable in space and in time, with charge and current densities |
| The energy for a moving observer | `observedEnergy`: `Γ (e + V · p)`, the Lorentz transformation |

## What is proved

| Paper | Lean |
| --- | --- |
| Equation (2.2) | `slope_of_angle` |
| Lemma 2.1 | `lemma_2_1` |
| Theorem 2.2 | `theorem_2_2` |
| Remark (e) after Theorem 2.2 | `remark_e_weight`, `remark_e`, `remark_e_from_start`, `remark_e_smaller` |
| Corollary 2.3 | `corollary_2_3` |
| Theorem 2.4 | `theorem_2_4` |
| Proposition 2.5 | `proposition_2_5` |
| Corollary 2.6 | `corollary_2_6` |
| Theorem 2.7 | `theorem_2_7`, `theorem_2_7_reached` |
| Theorem 2.8 | `theorem_2_8`, `theorem_2_8_spiral`, `theorem_2_8_diameter` |
| Corollary 2.9 | `corollary_2_9`, `corollary_2_9_reached` |

No result of others is assumed, and no step of the paper is a hypothesis. That the hypotheses can hold together is shown by the theorems themselves: `theorem_2_4`, `theorem_2_7_reached`, `theorem_2_8_spiral`, `theorem_2_8_diameter` and `corollary_2_9_reached` give particles and fields that satisfy them.

`theorem_2_4` states the momentum and the energy that are reached. The energy comes close to the limit of Theorem 2.2 if the rest energy `m c²` and the energy at the start are small compared with `K(β) q c B R`. The theorem also says that all motions without drag from this start have the same position and momentum from the time `0` to `T`, so the fields alone make the particle fly in this way.

## Where a proof takes another route than the paper

1. **Theorem 2.2.** The parameter of the path is the time, not the length. A path (`IsPath`) is given by the two inequalities of steps 1 and 2, along and across the direction of flight. The weight enters through `G = y sin ψ`, which solves `G' = S(G/sin ψ) sin ψ` between `0` and `π`. Beyond `ψ_T` it is constant, because `S = 0` above `1/β`.
2. **Lemma 2.1.** The equation for `G` has a bounded right side with a Lipschitz constant, also at `ψ = 0`. So Mathlib's theorem of Picard and Lindelöf and Grönwall's inequality give existence and uniqueness on the whole interval from `0` to `π`.
3. **Theorem 2.4.** Step 3 uses another argument for the sign of `e/sin ψ`. In step 7 the fields and the path are compared with Grönwall's inequality.
4. **Proposition 2.5, monotonicity.** The equations for two values of `β` are compared directly. The paper uses Theorems 2.2 and 2.4.
5. **Proposition 2.5, lower bound.** The simple field of steps 2 to 5 is used with an explicit parameter. Before that the particle flies half a circle without electric field, so that its path turns by more than `ψ_T`. Theorem 2.4 is not needed.
6. **Proposition 2.5, upper bounds.** The interval of `β/(1 + β)` is cut into 12 cells. Each cell has two polynomials as test functions in the sense of step 6 (`CertData.lean`). What has to be checked are signs of polynomials with integer coefficients (`CertPoly.lean`, `CertCell.lean`), and Lean's kernel does this with whole numbers. No computation outside Lean is used, and the bounds by hand and Appendix A are not needed.
7. **Corollary 2.6.** Its third part uses the bound 1.012 in place of 1.201.

## Theorems of others in the library

Six theorems on absolutely continuous functions in `HillasLimit/Proofs/Calculus.lean` come from the library Tau Ceti (Apache License 2.0), some of them shortened. They are proved there in full. Everything else rests on Mathlib.

## What is not formalized

1. That `S` is a concave function of `y` (Section 2.2). The proofs in Lean do not use it.
2. Remarks (a) to (d) after Theorem 2.2, and the numerical example 0.85 in place of 1.20 in Remark (e).
3. After Theorem 2.4: that a plasma comes as near to the limit for `E = cB`. In Lean the statement on the plasma is for `E < cB`, as in the theorem.
4. In the proof of Proposition 2.5 the bounds by hand (step 7, below 1.201 and 1.323). After the proposition the energy of the simple field with a rest mass, and the case `B = 0` with the number 2.1133.
5. The computation of Appendix A and its numbers 1.01142, 1.05696 and 0.017 percent.
6. The remarks after Theorem 2.7 on steady magnetic fields, on a field that is not zero only on a curve, and on a ring around a changing magnetic flux. Also the remark in Theorem 2.7 that Faraday's law gives a field without curl if both fields are steady.
7. The formula of the spiral in the proof of Theorem 2.8 is used in `HillasLimit/Proofs/SpiralField.lean`, but `theorem_2_8_spiral` states only the fields, the ball and the energies. Not in Lean is the remark in that proof on a bound of the electric field that changes with time.
8. Sections 1, 3 and 4: the estimates for machines and plasmas, the data on particles, the simulations of test particles, and the discussion.
