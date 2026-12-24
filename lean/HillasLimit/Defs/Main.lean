-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A particle in electric and magnetic fields: definitions

The setting of the paper: a charged particle with or without rest mass, the fields, the equation of
motion with a force against the motion, the conditions (H1) to (H3), and the constant of the law.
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

end HillasLimit
