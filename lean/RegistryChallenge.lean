-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A limit on the energy that electric and magnetic fields can give to a particle in a region of given size

The definitions and the compared theorems, with the numbers of the paper. This file imports Mathlib only and has open
proofs. The library in `HillasLimit/` proves the theorems, in `HillasLimit/Paper/Main.lean`.

An integral that does not converge has the value 0 in Lean. This does not happen in the two theorems with integrals. In
`corollary_2_3` the speed `‖v t‖` is at most `c`, and `v` is the derivative of `x` at almost every time. In
`theorem_2_7` the curve `g` is absolutely continuous, so it has a derivative at almost every place, which is
integrable, and the field is continuous and bounded on the region. At the other places `deriv g` has the value 0 in
Lean. They do not change the integral.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

/-- Space: three real coordinates with the usual length. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The vector product `u × w`. -/
noncomputable def cross (u w : Space) : Space :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp w))

/-! ## The particle -/

/-- The Lorentz factor `γ = (1 - v² / c²)^(-1/2)` of a velocity `v`. -/
noncomputable def lorentzFactor (c : ℝ) (v : Space) : ℝ := 1 / √(1 - ‖v‖ ^ 2 / c ^ 2)

/-- `v` is a velocity of a particle with rest mass `m` and momentum `p`. All theorems assume `m ≥ 0`, for `m < 0`
nothing is asked. For `m > 0` this means `|v| < c` and `p = γ m v`. For `m = 0` it means `|v| = c`, and
`v = c p / |p|` where `p ≠ 0`. A particle without rest mass has the speed `c` also where `p = 0`, and its direction is
then not determined. "At rest" always means `p = 0`. -/
def IsVelocity (c m : ℝ) (p v : Space) : Prop :=
  (0 < m → ‖v‖ < c ∧ p = (lorentzFactor c v * m) • v) ∧
    (m = 0 → ‖v‖ = c ∧ (p ≠ 0 → v = (c / ‖p‖) • p))

/-- The kinetic energy `W`: `(γ - 1) m c²` for `m > 0`, and `|p| c` for `m = 0`. -/
noncomputable def kineticEnergy (c m : ℝ) (p v : Space) : ℝ :=
  if m = 0 then ‖p‖ * c else (lorentzFactor c v - 1) * m * c ^ 2

/-- (H3), the motion of a particle with charge `q` and rest mass `m` from the time `t₀` to the time `t₁`: position `x`
and momentum `p` are absolutely continuous, `v` is the velocity that belongs to `p`, and at almost every time `x' = v`
and `p' = q (E + v × B) - lam v`, where the fields are taken at the place of the particle and `lam ≥ 0` is any drag
against the motion. -/
structure IsMotion (q c m : ℝ) (E B : Space → ℝ → Space) (lam : ℝ → ℝ) (x p v : ℝ → Space)
    (t₀ t₁ : ℝ) : Prop where
  velocity : ∀ t ∈ Icc t₀ t₁, IsVelocity c m (p t) (v t)
  drag_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ lam t
  position_ac : AbsolutelyContinuousOnInterval x t₀ t₁
  momentum_ac : AbsolutelyContinuousOnInterval p t₀ t₁
  position_deriv : ∀ᵐ t, t ∈ Icc t₀ t₁ → HasDerivAt x (v t) t
  momentum_deriv : ∀ᵐ t, t ∈ Icc t₀ t₁ →
    HasDerivAt p (q • (E (x t) t + cross (v t) (B (x t) t)) - lam t • v t) t

/-- (H1): from `t₀` to `t₁` the particle stays in a set of points no two of which are farther apart than `2 R`. -/
def StaysWithin (R : ℝ) (x : ℝ → Space) (t₀ t₁ : ℝ) : Prop :=
  ∃ region : Set Space, (∀ a ∈ region, ∀ b ∈ region, dist a b ≤ 2 * R) ∧
    ∀ t ∈ Icc t₀ t₁, x t ∈ region

/-- (H2): at almost every time the fields at the place of the particle obey `|E| ≤ E₀`, `|B| ≤ B₀`. -/
def FieldsBounded (E₀ B₀ : ℝ) (E B : Space → ℝ → Space) (x : ℝ → Space) (t₀ t₁ : ℝ) : Prop :=
  ∀ᵐ t, t ∈ Icc t₀ t₁ → ‖E (x t) t‖ ≤ E₀ ∧ ‖B (x t) t‖ ≤ B₀

/-! ## The constant -/

/-- The function `S` of the paper: for `0 ≤ y ≤ 1/β` the solution `S ≥ 0` of `S + β √(S² + y²) = 1`, that is
`S = sin a / (β + sin a)` where `y = cos a / (β + sin a)` and `0 ≤ a ≤ π/2` (`slope_of_angle`). It is continued by
constants on both sides. -/
noncomputable def slope (β y : ℝ) : ℝ :=
  if y ≤ 0 then 1 / (1 + β)
  else if 1 / β ≤ y then 0
  else (1 - β ^ 2 * y ^ 2) / (1 + β * √(1 + y ^ 2 - β ^ 2 * y ^ 2))

/-- `y` is a bounded continuous function on `(0, ψT]` with `(y sin ψ)' = (S(y) / θ) sin ψ` and `y → 0` for `ψ → 0`,
and it reaches the value `1/β` for the first time at `ψT`. The law of the paper has `θ = 1`. Remark (e), on particles
with a rest mass, has `θ = γ₁ / (γ₁ + 1)`. -/
structure IsWeight (θ β ψT : ℝ) (y : ℝ → ℝ) : Prop where
  pos : 0 < ψT
  continuousOn : ContinuousOn y (Ioc 0 ψT)
  bounded : ∃ M, ∀ ψ ∈ Ioc 0 ψT, |y ψ| ≤ M
  ode : ∀ ψ ∈ Ioo 0 ψT, HasDerivAt (fun s => y s * Real.sin s) (slope β (y ψ) / θ * Real.sin ψ) ψ
  tendsto_zero : Tendsto y (𝓝[>] 0) (𝓝 0)
  first : ∀ ψ ∈ Ioo 0 ψT, y ψ ≠ 1 / β
  reaches : y ψT = 1 / β

/-- The angle `ψ_T` at which the weight reaches `1/β`. For `θ > 0` and `β > 0` there is exactly one such angle, by
`lemma_2_1` for `θ = 1` and by `remark_e_weight` for every `θ`. So the infimum is taken over a set with one
element. -/
noncomputable def endAngle (θ β : ℝ) : ℝ := sInf {ψT | ∃ y, IsWeight θ β ψT y}

/-- The constant `K_θ(β) = 2 β / sin ψ_T` of Remark (e). -/
noncomputable def massConstant (θ β : ℝ) : ℝ := 2 * β / Real.sin (endAngle θ β)

/-- The constant of the law, `K(β) = 2 β / sin ψ_T`, with `β = E / (c B)`. -/
noncomputable def limitConstant (β : ℝ) : ℝ := massConstant 1 β

/-! ## Fields of the examples -/

/-- The rotation (curl) of a vector field. -/
noncomputable def curl (F : Space → Space) (a : Space) : Space :=
  let d (i j : Fin 3) : ℝ := fderiv ℝ F a (EuclideanSpace.single i 1) j
  WithLp.toLp 2 ![d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

/-- The divergence of a vector field. -/
noncomputable def divergence (F : Space → Space) (a : Space) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ F a (EuclideanSpace.single i 1) i

/-- Maxwell's equations for the fields `E`, `B`, differentiable in space and in time, with charge density `rho` and
current density `j`. -/
structure MaxwellEquations (ε₀ μ₀ : ℝ) (E B : Space → ℝ → Space) (rho : Space → ℝ → ℝ)
    (j : Space → ℝ → Space) : Prop where
  electric_space : ∀ t, Differentiable ℝ fun a => E a t
  magnetic_space : ∀ t, Differentiable ℝ fun a => B a t
  electric_time : ∀ a, Differentiable ℝ fun t => E a t
  magnetic_time : ∀ a, Differentiable ℝ fun t => B a t
  gauss : ∀ a t, ε₀ * divergence (fun z => E z t) a = rho a t
  no_monopoles : ∀ a t, divergence (fun z => B z t) a = 0
  faraday : ∀ a t, curl (fun z => E z t) a = -deriv (fun s => B a s) t
  ampere : ∀ a t, curl (fun z => B z t) a = μ₀ • (j a t + ε₀ • deriv (fun s => E a s) t)

/-! ## A moving observer -/

/-- The energy that an observer finds, for whom the frame of the region moves with the velocity `V`, when the particle
has the total energy `e` and the momentum `p` in the frame of the region (Lorentz transformation of energy and
momentum). -/
noncomputable def observedEnergy (c : ℝ) (V : Space) (e : ℝ) (p : Space) : ℝ :=
  lorentzFactor c V * (e + ⟪V, p⟫)

/-! ## The results

In all theorems on particles `q > 0` is the size of the charge (if the charge is negative, reverse both
fields), `c > 0` the speed of light, `m ≥ 0` the rest mass and `W` the kinetic energy. The bounds of the
magnetic and the electric field are `B₀ > 0` and `E₀ > 0`. The comments write `B` and `E` for them, as the
paper does, and `β = E / (c B)`. The limits `theorem_2_7` and `theorem_2_8` hold without the condition
`B₀ > 0`. The examples have a radius `R > 0`. -/

/-- Equation (2.2) of the paper: for `β > 0`, `0 ≤ a ≤ π/2` and `y = cos a / (β + sin a)` the function `S` has the
value `sin a / (β + sin a)`. -/
theorem slope_of_angle {β a : ℝ} (hβ : 0 < β) (ha : a ∈ Icc 0 (Real.pi / 2)) :
    slope β (Real.cos a / (β + Real.sin a)) = Real.sin a / (β + Real.sin a) := by
  sorry

/-- **Lemma 2.1.** For every `β > 0` there is exactly one bounded continuous function `y` on an interval `(0, ψ_T]`
with `(y sin ψ)' = S(y) sin ψ` and `y → 0` for `ψ → 0` that reaches the value `1/β` for the first time at `ψ_T`. Here
`π/2 < ψ_T < π`, and `y` is strictly increasing. -/
theorem lemma_2_1 {β : ℝ} (hβ : 0 < β) :
    ∃ y, IsWeight 1 β (endAngle 1 β) y ∧
      (∀ ψT z, IsWeight 1 β ψT z → ψT = endAngle 1 β ∧ EqOn z y (Ioc 0 ψT)) ∧
      Real.pi / 2 < endAngle 1 β ∧ endAngle 1 β < Real.pi ∧
      StrictMonoOn y (Ioc 0 (endAngle 1 β)) := by
  sorry

/-- **Remark (e), the weight.** With `S / θ` in place of `S`, `θ > 0`, there is again exactly one weight for every
`β > 0`. It reaches `1/β` beyond `π/2` and before `π`, and it is strictly increasing. -/
theorem remark_e_weight {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∃ y, IsWeight θ β (endAngle θ β) y ∧
      (∀ ψT z, IsWeight θ β ψT z → ψT = endAngle θ β ∧ EqOn z y (Ioc 0 ψT)) ∧
      Real.pi / 2 < endAngle θ β ∧ endAngle θ β < Real.pi ∧
      StrictMonoOn y (Ioc 0 (endAngle θ β)) := by
  sorry

section Limit

variable {q c m B₀ E₀ R t₀ t₁ : ℝ} {E B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}

/-- **Theorem 2.2 (the limit).** Under (H1) to (H3), `W(t₁) ≤ W(t₀) + K(β) q c B R` with `β = E / (c B)`. If the
particle was at rest (`p = 0`) at some time between `t₀` and `t₁`, then `W(t₁) ≤ K(β) q c B R`. -/
theorem theorem_2_2 (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) :
    kineticEnergy c m (p t₁) (v t₁) ≤
        kineticEnergy c m (p t₀) (v t₀) + limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) ∧
      ((∃ t ∈ Icc t₀ t₁, p t = 0) →
        kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R)) := by
  sorry

/-- **Remark (e).** With a rest mass `m > 0` the constant can be made smaller: if `γ ≤ γ₁` on the way, the limit holds
with `K_θ(β)` in place of `K(β)`, where `θ = γ₁ / (γ₁ + 1)`. -/
theorem remark_e (hq : 0 < q) (hc : 0 < c) (hm : 0 < m) (hB : 0 < B₀) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) {γ₁ : ℝ}
    (hγ : ∀ t ∈ Icc t₀ t₁, lorentzFactor c (v t) ≤ γ₁) :
    kineticEnergy c m (p t₁) (v t₁) ≤ kineticEnergy c m (p t₀) (v t₀) +
        massConstant (γ₁ / (γ₁ + 1)) (E₀ / (c * B₀)) * (q * c * B₀ * R) ∧
      ((∃ t ∈ Icc t₀ t₁, p t = 0) → kineticEnergy c m (p t₁) (v t₁) ≤
        massConstant (γ₁ / (γ₁ + 1)) (E₀ / (c * B₀)) * (q * c * B₀ * R)) := by
  sorry

/-- **Remark (e), without a bound on `γ` as a condition.** Theorem 2.2 itself gives the bound `γ ≤ γ₁` with
`γ₁ = 1 + (W(t₀) + K(β) q c B R) / (m c²)`. So for `m > 0` and a given energy at the start the constant `K(β)` is
never the best one: `K_θ(β)` with `θ = γ₁ / (γ₁ + 1)` is smaller. -/
theorem remark_e_from_start (hq : 0 < q) (hc : 0 < c) (hm : 0 < m) (hB : 0 < B₀) (hE : 0 < E₀)
    (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (region : StaysWithin R x t₀ t₁) (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) {γ₁ : ℝ}
    (hγ : γ₁ = 1 + (kineticEnergy c m (p t₀) (v t₀) +
      limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R)) / (m * c ^ 2)) :
    (∀ t ∈ Icc t₀ t₁, lorentzFactor c (v t) ≤ γ₁) ∧
      kineticEnergy c m (p t₁) (v t₁) ≤ kineticEnergy c m (p t₀) (v t₀) +
        massConstant (γ₁ / (γ₁ + 1)) (E₀ / (c * B₀)) * (q * c * B₀ * R) ∧
      0 < massConstant (γ₁ / (γ₁ + 1)) (E₀ / (c * B₀)) ∧
      massConstant (γ₁ / (γ₁ + 1)) (E₀ / (c * B₀)) < limitConstant (E₀ / (c * B₀)) := by
  sorry

/-- **Corollary 2.3 (what a region can hold).** Under (H1) to (H3), if the path of the particle between `t₀` and `t₁`
is longer than `6 R`, then `W(t₁) ≤ K(β) q c B R`, whatever `W(t₀)` is. -/
theorem corollary_2_3 (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) (long : 6 * R < ∫ t in t₀..t₁, ‖v t‖) :
    kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  sorry

/-- **Corollary 2.6 (small energy at the start).** Under (H1) to (H3), `W(t₁) ≤ K(β) q c B R` holds if
`W(t₀) ≤ (3/4) q c B R / (1 + β)²`. For `E ≤ c B` it is enough that `W(t₀) ≤ q c B R / 5`, or that
`W(t₀) ≤ 0.05 W(t₁)`. -/
theorem corollary_2_6 (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (small : kineticEnergy c m (p t₀) (v t₀) ≤ 3 / 4 * (q * c * B₀ * R) / (1 + E₀ / (c * B₀)) ^ 2 ∨
      E₀ ≤ c * B₀ ∧ kineticEnergy c m (p t₀) (v t₀) ≤ q * c * B₀ * R / 5 ∨
      E₀ ≤ c * B₀ ∧ kineticEnergy c m (p t₀) (v t₀) ≤ 5 / 100 * kineticEnergy c m (p t₁) (v t₁)) :
    kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  sorry

end Limit

/-- **Remark (e), the smaller constant.** `K_θ(β) < K(β)` for `0 < θ < 1` and `β > 0`. -/
theorem remark_e_smaller {θ β : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hβ : 0 < β) :
    massConstant θ β < limitConstant β := by
  sorry

/-- **Theorem 2.4 (sharpness).** Let `0 < ε < 1` and `0 < p₀ < q B R`. There are a magnetic field that is uniform,
constant and of size `B`, and an electric field that is uniform in space, smooth in time and at most `E` in size. They
obey Maxwell's equations without any charge, with the current density `-ε₀ dE/dt`. A particle that starts in a ball of
radius `R` with a momentum of size `p₀` stays in the ball without drag and reaches at least the momentum
`(1 - ε) K(β) q B R`. Its kinetic energy is then at least `(1 - ε) K(β) q c B R - m c²`. Every motion without drag in
these fields from the time `0` to `T` that begins with the same position and momentum has the same position and
momentum all the time. If `E < c B`, these are the fields of an ideally conducting plasma that moves as a whole with
the velocity `E × B / B²`, which is at most `E / B`. -/
theorem theorem_2_4 {q c m B₀ E₀ R ε p₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀)
    (hE : 0 < E₀) (hR : 0 < R) (hε : 0 < ε) (hε' : ε < 1) (hp : 0 < p₀) (hp' : p₀ < q * B₀ * R) :
    ∃ (e : ℝ → Space) (b : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      ‖b‖ = B₀ ∧ ContDiff ℝ ∞ e ∧ (∀ t, ‖e t‖ ≤ E₀) ∧
      (∀ ε₀ μ₀ : ℝ, MaxwellEquations ε₀ μ₀ (fun _ t => e t) (fun _ _ => b) (fun _ _ => 0)
        (fun _ t => -(ε₀ • deriv e t))) ∧
      IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T ∧
      ‖p 0‖ = p₀ ∧
      (∀ x' p' v' : ℝ → Space, IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x' p' v' 0 T →
        x' 0 = x 0 → p' 0 = p 0 → ∀ t ∈ Icc 0 T, x' t = x t ∧ p' t = p t) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧
      (1 - ε) * limitConstant (E₀ / (c * B₀)) * (q * B₀ * R) ≤ ‖p T‖ ∧
      (1 - ε) * limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) - m * c ^ 2 ≤
        kineticEnergy c m (p T) (v T) ∧
      (E₀ < c * B₀ → ∀ t, ‖(1 / B₀ ^ 2) • cross (e t) b‖ ≤ E₀ / B₀ ∧
        e t + cross ((1 / B₀ ^ 2) • cross (e t) b) b = 0) := by
  sorry

/-- **Proposition 2.5.** `K(β)` does not fall and `K(β)/β` does not rise when `β` grows, and
`1 + 2β ≤ K(β) ≤ 1.057 (1 + 2β)` for every `β > 0`, and `K(β) ≤ 1.012 (1 + 2β)` for `β ≤ 1`. -/
theorem proposition_2_5 :
    MonotoneOn limitConstant (Ioi 0) ∧ AntitoneOn (fun β => limitConstant β / β) (Ioi 0) ∧
      ∀ β : ℝ, 0 < β → 1 + 2 * β ≤ limitConstant β ∧
        limitConstant β ≤ 1057 / 1000 * (1 + 2 * β) ∧
        (β ≤ 1 → limitConstant β ≤ 1012 / 1000 * (1 + 2 * β)) := by
  sorry

/-- **Theorem 2.7 (steady fields), the limit.** Under (H1) to (H3) suppose in addition that the region is convex, and
that everywhere in it `E` is continuous, does not depend on time, is at most `E₀` in size and has no curl: its
integral along every closed (absolutely continuous) curve in the region is zero. Then
`W(t₁) - W(t₀) ≤ q E |x(t₁) - x(t₀)| ≤ 2 q E R`. -/
theorem theorem_2_7 {q c m B₀ E₀ R t₀ t₁ : ℝ} {B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}
    (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    {region : Set Space} (diameter : ∀ a ∈ region, ∀ b ∈ region, dist a b ≤ 2 * R)
    (convex : Convex ℝ region) (stays : ∀ t ∈ Icc t₀ t₁, x t ∈ region)
    {F : Space → Space} (continuous : ContinuousOn F region) (bounded : ∀ a ∈ region, ‖F a‖ ≤ E₀)
    (no_curl : ∀ (g : ℝ → Space) (a b : ℝ), a ≤ b → AbsolutelyContinuousOnInterval g a b →
      (∀ s ∈ Icc a b, g s ∈ region) → g a = g b → ∫ s in a..b, ⟪F (g s), deriv g s⟫ = 0)
    (motion : IsMotion q c m (fun a _ => F a) B lam x p v t₀ t₁)
    (fields : ∀ᵐ t, t ∈ Icc t₀ t₁ → ‖B (x t) t‖ ≤ B₀) :
    kineticEnergy c m (p t₁) (v t₁) - kineticEnergy c m (p t₀) (v t₀) ≤ q * E₀ * ‖x t₁ - x t₀‖ ∧
      q * E₀ * ‖x t₁ - x t₀‖ ≤ 2 * q * E₀ * R := by
  sorry

/-- **Theorem 2.7 (steady fields), the limit is reached.** Between two points at the distance `2 R` a uniform field
along the line between them gives `2 q E R` to a particle that starts at rest (`p = 0`) at one of them, without
magnetic field and drag. The particle stays on the line between the two points. -/
theorem theorem_2_7_reached {q c m E₀ R : ℝ} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀)
    (hR : 0 < R) {a b : Space} (hab : dist a b = 2 * R) :
    ∃ (e : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧ ‖e‖ = E₀ ∧ (∃ k : ℝ, 0 < k ∧ e = k • (b - a)) ∧
      IsMotion q c m (fun _ _ => e) (fun _ _ => 0) (fun _ => 0) x p v 0 T ∧
      p 0 = 0 ∧ x 0 = a ∧ x T = b ∧ (∀ t ∈ Icc 0 T, x t ∈ segment ℝ a b) ∧
      kineticEnergy c m (p T) (v T) - kineticEnergy c m (p 0) (v 0) = 2 * q * E₀ * R := by
  sorry

/-- **Theorem 2.8 (time), the limit.** Under (H2) and (H3) and for `t₁ ≥ t₀`, `W(t₁) - W(t₀) ≤ q E c (t₁ - t₀)`. -/
theorem theorem_2_8 {q c m B₀ E₀ t₀ t₁ : ℝ} {E B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}
    (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) :
    kineticEnergy c m (p t₁) (v t₁) - kineticEnergy c m (p t₀) (v t₀) ≤ q * E₀ * c * (t₁ - t₀) := by
  sorry

/-- **Theorem 2.8 (time), the limit is reached.** For `m = 0` and without drag, in a ball of radius `R`, from any
energy `W₀ > 0` at the start up to `√(1 + β²) q c B R`, the energy grows at the rate `q E c` until it is
`√(1 + β²) q c B R`. Here the magnetic field is uniform and constant, and the electric field is uniform in space. -/
theorem theorem_2_8_spiral {q c B₀ E₀ R W₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hB : 0 < B₀) (hE : 0 < E₀)
    (hR : 0 < R) (hW : 0 < W₀) (hW' : W₀ ≤ √(1 + (E₀ / (c * B₀)) ^ 2) * (q * c * B₀ * R)) :
    ∃ (e : ℝ → Space) (b : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      (∀ t, ‖e t‖ = E₀) ∧ ‖b‖ = B₀ ∧
      IsMotion q c 0 (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ kineticEnergy c 0 (p 0) (v 0) = W₀ ∧
      (∀ t ∈ Icc 0 T, kineticEnergy c 0 (p t) (v t) - W₀ = q * E₀ * c * t) ∧
      kineticEnergy c 0 (p T) (v T) = √(1 + (E₀ / (c * B₀)) ^ 2) * (q * c * B₀ * R) := by
  sorry

/-- **Theorem 2.8 (time), the limit is reached on a diameter.** For `m = 0`, with another field, without magnetic
field and drag, the energy grows at the rate `q E c` until the gain is `2 q E R`, in a ball of radius `R`, from any
energy `W₀ > 0` at the start. -/
theorem theorem_2_8_diameter {q c E₀ R W₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hE : 0 < E₀) (hR : 0 < R)
    (hW : 0 < W₀) :
    ∃ (e : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧ ‖e‖ = E₀ ∧
      IsMotion q c 0 (fun _ _ => e) (fun _ _ => 0) (fun _ => 0) x p v 0 T ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ kineticEnergy c 0 (p 0) (v 0) = W₀ ∧
      (∀ t ∈ Icc 0 T, kineticEnergy c 0 (p t) (v t) - W₀ = q * E₀ * c * t) ∧
      kineticEnergy c 0 (p T) (v T) - W₀ = 2 * q * E₀ * R := by
  sorry

/-- **Corollary 2.9 (moving source), the limit.** Let the region move with the velocity `V`, `|V| < c`, relative to an
observer, and let (H1) to (H3) hold in the frame of the region with the bounds `B₀`, `E₀` and `R`. Then the observer
finds a total energy of at most `Γ (1 + |V|/c) (m c² + W₀ + K(β) q c B R)`. -/
theorem corollary_2_9 {q c m B₀ E₀ R t₀ t₁ : ℝ} {E B : Space → ℝ → Space} {lam : ℝ → ℝ}
    {x p v : ℝ → Space} {V : Space}
    (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀) (ht : t₀ ≤ t₁) (hV : ‖V‖ < c)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) :
    observedEnergy c V (m * c ^ 2 + kineticEnergy c m (p t₁) (v t₁)) (p t₁) ≤
      lorentzFactor c V * (1 + ‖V‖ / c) * (m * c ^ 2 + kineticEnergy c m (p t₀) (v t₀) +
        limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R)) := by
  sorry

/-- **Corollary 2.9 (moving source), sharpness.** For `0 < ε < 1` there are fields in a ball of radius `R` that moves
with the velocity `V`, `|V| < c`, and a particle without drag in it whose momentum at the start, in the frame of the
region, is as small as we like, for which the observer finds a total energy of at least `1 - ε` times
`Γ (1 + |V|/c) K(β) q c B R`. -/
theorem corollary_2_9_reached {q c m B₀ E₀ R ε δ : ℝ} {V : Space} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m)
    (hB : 0 < B₀) (hE : 0 < E₀) (hR : 0 < R) (hV : ‖V‖ < c) (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∃ (E B : Space → ℝ → Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      IsMotion q c m E B (fun _ => 0) x p v 0 T ∧ (∀ a t, ‖E a t‖ ≤ E₀ ∧ ‖B a t‖ ≤ B₀) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ 0 < ‖p 0‖ ∧ ‖p 0‖ < δ ∧
      (1 - ε) * (lorentzFactor c V * (1 + ‖V‖ / c) * (limitConstant (E₀ / (c * B₀)) *
        (q * c * B₀ * R))) ≤ observedEnergy c V (m * c ^ 2 + kineticEnergy c m (p T) (v T)) (p T) := by
  sorry

end HillasLimit
