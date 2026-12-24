-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.ProfileParam

/-!
# An upper bound for the constant from one test function

Put `v = 1 - cos (ψ/2)`. A function `g(v)` with `g(0) = 0` that obeys the inequality below for
`0 ≤ v ≤ e` gives `K(D/A) ≤ 2 / (A g(e))`. The reason is that `A g(1 - cos (ψ/2))` grows at most as
fast as the weight `G`.
-/

@[expose] public section

namespace HillasLimit

open Set

/-- The inequality for `g` says that `A g'/(4 cos (ψ/2))` is at most the value of `S`. -/
theorem le_slope_of_ineq {A D c s g g' : ℝ} (hA : 0 < A) (hD : 0 < D) (hc : 0 < c) (hs : 0 < s)
    (h1 : 0 ≤ 4 * c - A * g')
    (h2 : D ^ 2 * (s ^ 2 * g' ^ 2 + 4 * g ^ 2) ≤ s ^ 2 * (4 * c - A * g') ^ 2) :
    A * g' / (4 * c) ≤ slope (D / A) (A * g / (2 * s * c)) := by
  have hβ : 0 < D / A := div_pos hD hA
  rcases le_total (A * g' / (4 * c)) 0 with h0 | h0
  · exact h0.trans (slope_nonneg hβ _)
  refine le_trans (le_slope hβ h0 (abs_nonneg (A * g / (2 * s * c))) ?_)
    (slope_antitone hβ (le_abs_self _))
  have h3 : 1 - A * g' / (4 * c) = (4 * c - A * g') / (4 * c) := by field_simp
  have h4 : 0 ≤ 1 - A * g' / (4 * c) := by rw [h3]; positivity
  have h5 : √((A * g' / (4 * c)) ^ 2 + |A * g / (2 * s * c)| ^ 2)
      ≤ (1 - A * g' / (4 * c)) / (D / A) := by
    rw [Real.sqrt_le_left (by positivity), sq_abs, h3]
    have h6 : (A * g' / (4 * c)) ^ 2 + (A * g / (2 * s * c)) ^ 2
        = A ^ 2 * (s ^ 2 * g' ^ 2 + 4 * g ^ 2) / (16 * c ^ 2 * s ^ 2) := by
      field_simp; ring
    have h7 : ((4 * c - A * g') / (4 * c) / (D / A)) ^ 2
        = A ^ 2 * (s ^ 2 * (4 * c - A * g') ^ 2 / D ^ 2) / (16 * c ^ 2 * s ^ 2) := by
      field_simp; ring
    rw [h6, h7]
    have h8 : s ^ 2 * g' ^ 2 + 4 * g ^ 2 ≤ s ^ 2 * (4 * c - A * g') ^ 2 / D ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    gcongr
  rw [le_div_iff₀ hβ] at h5
  linarith

/-- The bound for the constant from a test function `g`. -/
theorem limitConstant_le_of_subsolution {A D e : ℝ} {g g' : ℝ → ℝ} (hA : 0 < A) (hD : 0 < D)
    (he : 0 ≤ e) (he' : e < 1) (hg : ∀ v, HasDerivAt g (g' v) v) (h0 : g 0 = 0)
    (h1 : ∀ v ∈ Icc 0 e, 0 ≤ 4 * (1 - v) - A * g' v)
    (h2 : ∀ v ∈ Icc 0 e, D ^ 2 * (v * (2 - v) * g' v ^ 2 + 4 * g v ^ 2)
      ≤ v * (2 - v) * (4 * (1 - v) - A * g' v) ^ 2)
    (hpos : 0 < g e) : limitConstant (D / A) ≤ 2 / (A * g e) := by
  have hβ : 0 < D / A := div_pos hD hA
  obtain ⟨ψT, G, hG⟩ := exists_isProfile one_pos hβ
  set b : ℝ := 2 * Real.arccos (1 - e) with hb
  have hb0 : 0 ≤ b := by have := Real.arccos_nonneg (1 - e); positivity
  have hb1 : b ≤ Real.pi := by
    have : Real.arccos (1 - e) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (by linarith)
    linarith
  have hcosb : Real.cos (b / 2) = 1 - e := by
    rw [hb, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by linarith) (by linarith)]
  have hder : ∀ ψ, HasDerivAt (fun ψ => A * g (1 - Real.cos (ψ / 2)))
      (A * (g' (1 - Real.cos (ψ / 2)) * (Real.sin (ψ / 2) / 2))) ψ := by
    intro ψ
    have h3 : HasDerivAt (fun ψ : ℝ => 1 - Real.cos (ψ / 2)) (Real.sin (ψ / 2) / 2) ψ := by
      have h4 := ((Real.hasDerivAt_cos (ψ / 2)).comp ψ ((hasDerivAt_id ψ).div_const 2)).const_sub 1
      refine (h4.congr_deriv ?_)
      simp; ring
    exact ((hg _).comp ψ h3).const_mul A
  have hle : A * g (1 - Real.cos (b / 2)) ≤ G b := by
    refine hG.comparison (g := fun ψ => A * g (1 - Real.cos (ψ / 2))) one_pos hβ hb0 hb1
      (fun ψ _ => (hder ψ).continuousAt.continuousWithinAt) (by simp [h0])
      (fun ψ _ => (hder ψ).hasDerivWithinAt) ?_
    intro ψ hψ
    rcases eq_or_lt_of_le hψ.1 with h3 | h3
    · subst h3; simp [rate]
    have hψ2 : 0 < ψ / 2 := by linarith
    have hψπ : ψ / 2 < Real.pi / 2 := by linarith [hψ.2]
    have hs : 0 < Real.sin (ψ / 2) := Real.sin_pos_of_pos_of_lt_pi hψ2 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos (ψ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψπ⟩
    have hc1 : 1 - e ≤ Real.cos (ψ / 2) := by
      rw [← hcosb]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hψ2.le (by linarith [Real.pi_pos])
        (by linarith [hψ.2])
    have hv : 1 - Real.cos (ψ / 2) ∈ Icc 0 e :=
      ⟨by linarith [Real.cos_le_one (ψ / 2)], by linarith⟩
    have hsin : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have hsq : (1 - Real.cos (ψ / 2)) * (2 - (1 - Real.cos (ψ / 2))) = Real.sin (ψ / 2) ^ 2 := by
      rw [Real.sin_sq]; ring
    have h5 := h1 _ hv
    have h6 := h2 _ hv
    rw [hsq] at h6
    rw [sub_sub_cancel] at h5 h6
    have h7 := le_slope_of_ineq hA hD hc hs h5 h6
    rw [rate, hsin, div_one]
    calc A * (g' (1 - Real.cos (ψ / 2)) * (Real.sin (ψ / 2) / 2))
        = A * g' (1 - Real.cos (ψ / 2)) / (4 * Real.cos (ψ / 2))
          * (2 * Real.sin (ψ / 2) * Real.cos (ψ / 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [hcosb, sub_sub_cancel] at hle
  have hend := hle.trans (hG.le_end one_pos hβ ⟨hb0, hb1⟩)
  rw [limitConstant, hG.massConstant_eq one_pos hβ]
  have : 0 < A * g e := mul_pos hA hpos
  gcongr

end HillasLimit
