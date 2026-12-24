-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Profile
public import HillasLimit.Proofs.Turning

/-!
# The proof of the limit for a path

A path with direction of flight `n`, speed `s` and energy `W`, for which only the two inequalities along
and across the path are used. The parameter may be the time or any other one.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- A path `x` with the direction of flight `n`, the speed `s ≥ 0` and the energy `W ≥ 0`. At almost
every time there are numbers `u`, `w` with `u² + w² ≤ β²` such that `W' ≤ s A u` (along the path) and
`W |n'| ≤ θ s A (w + 1)` (across the path). For a particle `A = q c B`. -/
structure IsPath (θ β A : ℝ) (x n : ℝ → Space) (W s : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  unit : ∀ t ∈ Icc a b, ‖n t‖ = 1
  energy_nonneg : ∀ t ∈ Icc a b, 0 ≤ W t
  speed_nonneg : ∀ t ∈ Icc a b, 0 ≤ s t
  position_ac : AbsolutelyContinuousOnInterval x a b
  direction_ac : AbsolutelyContinuousOnInterval n a b
  energy_ac : AbsolutelyContinuousOnInterval W a b
  position_deriv : ∀ᵐ t, t ∈ Icc a b → HasDerivAt x (s t • n t) t
  key : ∀ᵐ t, t ∈ Icc a b → ∃ u w : ℝ, u ^ 2 + w ^ 2 ≤ β ^ 2 ∧ deriv W t ≤ s t * A * u ∧
    W t * ‖deriv n t‖ ≤ θ * (s t * A * (w + 1))

/-- The angle `ψ(t) = ψT - ∫_t^b |n'|` of step 4: the path is looked at from its end. -/
noncomputable def lookBack (n : ℝ → Space) (ψT b t : ℝ) : ℝ := ψT - ∫ r in t..b, ‖deriv n r‖

variable {θ β A ψT a b : ℝ} {G : ℝ → ℝ} {x n : ℝ → Space} {W s : ℝ → ℝ}

theorem IsPath.mono (path : IsPath θ β A x n W s a b) {a' b' : ℝ} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) : IsPath θ β A x n W s a' b' := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact
    { le := hab
      unit := fun t ht => path.unit t (hsub ht)
      energy_nonneg := fun t ht => path.energy_nonneg t (hsub ht)
      speed_nonneg := fun t ht => path.speed_nonneg t (hsub ht)
      position_ac := ac_mono path.position_ac ha hab hb
      direction_ac := ac_mono path.direction_ac ha hab hb
      energy_ac := ac_mono path.energy_ac ha hab hb
      position_deriv := by filter_upwards [path.position_deriv] with t ht h using ht (hsub h)
      key := by filter_upwards [path.key] with t ht h using ht (hsub h) }

theorem IsPath.speed_integrable (path : IsPath θ β A x n W s a b) :
    IntervalIntegrable s volume a b := by
  have hI : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le path.le]
    exact Ioc_subset_Icc_self
  have h1 : IntervalIntegrable (fun t => s t • n t) volume a b := by
    refine intervalIntegrable_of_ae_hasDerivAt path.position_ac ?_
    filter_upwards [path.position_deriv] with t ht h using ht (hI h)
  refine h1.norm.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun t ht => ?_
  simp only [norm_smul, path.unit t (hI ht), mul_one, Real.norm_of_nonneg (path.speed_nonneg t (hI ht))]

theorem IsPath.turning_integrable (path : IsPath θ β A x n W s a b) :
    IntervalIntegrable (fun t => ‖deriv n t‖) volume a b :=
  (intervalIntegrable_deriv path.direction_ac).norm

/-- The turning between two points of a path is a part of the whole turning. -/
theorem IsPath.turning_integrable_sub (path : IsPath θ β A x n W s a b) {t r : ℝ}
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    IntervalIntegrable (fun t => ‖deriv n t‖) volume t r := by
  refine path.turning_integrable.mono_set ?_
  rw [uIcc_of_le path.le]
  exact uIcc_subset_Icc ht hr

theorem IsPath.lookBack_sub (path : IsPath θ β A x n W s a b) {t r : ℝ}
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    lookBack n ψT b r - lookBack n ψT b t = ∫ u in t..r, ‖deriv n u‖ := by
  have hb : b ∈ Icc a b := right_mem_Icc.2 path.le
  have := intervalIntegral.integral_add_adjacent_intervals (path.turning_integrable_sub ht hr)
    (path.turning_integrable_sub hr hb)
  unfold lookBack
  linarith

theorem IsPath.lookBack_monotoneOn (path : IsPath θ β A x n W s a b) :
    MonotoneOn (lookBack n ψT b) (Icc a b) := by
  intro t ht r hr htr
  rw [← sub_nonneg, path.lookBack_sub ht hr]
  exact intervalIntegral.integral_nonneg htr fun u _ => norm_nonneg _

theorem lookBack_end : lookBack n ψT b b = ψT := by
  simp [lookBack]

/-- `ψ` is absolutely continuous. -/
theorem IsPath.lookBack_ac (path : IsPath θ β A x n W s a b) :
    AbsolutelyContinuousOnInterval (lookBack n ψT b) a b := by
  have h1 : AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, ‖deriv n r‖) a b :=
    absolutelyContinuousOnInterval_integral path.turning_integrable left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => lookBack n ψT b a) a b :=
    (LipschitzWith.const (lookBack n ψT b a)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (h2.fun_add h1).congr fun t ht => ?_
  rw [uIcc_of_le path.le] at ht
  have := path.lookBack_sub (ψT := ψT) (left_mem_Icc.2 path.le) ht
  simp only
  linarith

theorem IsPath.lookBack_continuousOn (path : IsPath θ β A x n W s a b) :
    ContinuousOn (lookBack n ψT b) (Icc a b) := by
  have := (path.lookBack_ac (ψT := ψT)).continuousOn
  rwa [uIcc_of_le path.le] at this

/-- `ψ' = |n'|` at almost every time. -/
theorem IsPath.lookBack_hasDerivAt (path : IsPath θ β A x n W s a b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt (lookBack n ψT b) ‖deriv n t‖ t := by
  have h1 := path.turning_integrable.ae_hasDerivAt_integral
  have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, ha, hb] with t ht hta htb hmem
  have hI : t ∈ Ioo a b := ⟨lt_of_le_of_ne hmem.1 (Ne.symm hta), lt_of_le_of_ne hmem.2 htb⟩
  have h2 := ht (by rw [uIcc_of_le path.le]; exact hmem) a (by rw [uIcc_of_le path.le]; exact left_mem_Icc.2 path.le)
  have h3 := h2.const_add (lookBack n ψT b a)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hI.1 hI.2] with r hr
  have := path.lookBack_sub (ψT := ψT) (left_mem_Icc.2 path.le) (Ioo_subset_Icc_self hr)
  linarith

end HillasLimit
