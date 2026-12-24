-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.PathWeighted
public import HillasLimit.Proofs.PathChord

/-!
# The limit for a path
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {θ β A ψT a b : ℝ} {G : ℝ → ℝ} {x n : ℝ → Space} {W s : ℝ → ℝ}

/-- `lookBack` does not depend on the beginning of the path. The weighted inequality and the chord
together, from a point `r` of the path to its end. -/
theorem IsPath.weighted_chord {R r : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hA : 0 ≤ A)
    (hG : IsProfile θ β ψT G) (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R) (hr : r ∈ Icc a b)
    (h : 0 ≤ lookBack n ψT b r) :
    G ψT * W b - G (lookBack n ψT b r) * W r ≤ A * (2 * R) := by
  have path' := path.mono hr.1 hr.2 le_rfl
  refine (path'.weighted hθ hβ hA hG h).trans (mul_le_mul_of_nonneg_left ?_ hA)
  refine (path'.chord hG.half_pi_lt.le hG.lt_pi.le h).trans ?_
  rw [← dist_eq_norm]
  exact region b (right_mem_Icc.2 path.le) r hr

/-- If the path turns by at least `ψT`, the limit holds for the energy itself. -/
theorem IsPath.limit_of_turning {R : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hA : 0 ≤ A)
    (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R)
    (h : endAngle θ β ≤ ∫ t in a..b, ‖deriv n t‖) : W b ≤ massConstant θ β * (A * R) := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile hθ hβ
  rw [hG.endAngle_eq hθ hβ] at h
  have hT : 0 < ψT := lt_trans (by positivity) hG.half_pi_lt
  have hGT : 0 < G ψT := hG.pos ψT ⟨hT, hG.lt_pi.le⟩
  have h0 : (0 : ℝ) ∈ Icc (lookBack n ψT b a) (lookBack n ψT b b) := by
    rw [lookBack_end]
    refine ⟨?_, hT.le⟩
    unfold lookBack
    linarith
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc path.le path.lookBack_continuousOn h0
  have h1 := path.weighted_chord hθ hβ hA hG region hr hr0.ge
  rw [hr0, hG.zero, zero_mul, sub_zero] at h1
  rw [hG.massConstant_eq hθ hβ, div_mul_eq_mul_div, le_div_iff₀ hGT]
  linarith

/-- The limit for a path. -/
theorem IsPath.limit {R : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hA : 0 ≤ A)
    (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R) :
    W b ≤ W a + massConstant θ β * (A * R) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 path.le
  have hWa := path.energy_nonneg a ha
  rcases le_total (endAngle θ β) (∫ t in a..b, ‖deriv n t‖) with h | h
  · linarith [path.limit_of_turning hθ hβ hA region h]
  obtain ⟨ψT, G, hG⟩ := exists_isProfile hθ hβ
  rw [hG.endAngle_eq hθ hβ] at h
  have hT : 0 < ψT := lt_trans (by positivity) hG.half_pi_lt
  have hGT : 0 < G ψT := hG.pos ψT ⟨hT, hG.lt_pi.le⟩
  have h0 : 0 ≤ lookBack n ψT b a := by
    unfold lookBack
    linarith
  have h0' : lookBack n ψT b a ≤ ψT := by
    have := path.lookBack_monotoneOn (ψT := ψT) ha (right_mem_Icc.2 path.le) path.le
    rwa [lookBack_end] at this
  have h1 := path.weighted_chord hθ hβ hA hG region ha h0
  have h2 := hG.le_end hθ hβ ⟨h0, h0'.trans hG.lt_pi.le⟩
  have h3 := mul_le_mul_of_nonneg_right h2 hWa
  rw [hG.massConstant_eq hθ hβ, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hGT]
  linarith

/-- Corollary 2.3 for a path. -/
theorem IsPath.limit_of_long {R : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hA : 0 ≤ A)
    (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R)
    (h : 4 * √2 * R < ∫ t in a..b, s t) : W b ≤ massConstant θ β * (A * R) := by
  refine path.limit_of_turning hθ hβ hA region ?_
  obtain ⟨ψT, G, hG⟩ := exists_isProfile hθ hβ
  rw [hG.endAngle_eq hθ hβ]
  by_contra hlt
  push Not at hlt
  exact absurd (path.length_le region (hlt.trans hG.lt_pi)) (not_le.2 h)

end HillasLimit
