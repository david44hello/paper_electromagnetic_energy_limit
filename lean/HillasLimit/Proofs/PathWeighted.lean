-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Path

/-!
# The weighted inequality along a path
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {θ β A ψT a b : ℝ} {G : ℝ → ℝ} {x n : ℝ → Space} {W s : ℝ → ℝ}

/-- `G` has a Lipschitz constant on `[0, π]`. -/
theorem IsProfile.lipschitzOnWith (hθ : 0 < θ) (hβ : 0 < β) (hG : IsProfile θ β ψT G) :
    LipschitzOnWith (Real.toNNReal (1 / θ)) G (Icc 0 Real.pi) := by
  refine (convex_Icc 0 Real.pi).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hG.deriv fun ψ hψ => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  have hs : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc hψ
  have h0 := slope_nonneg hβ (G ψ / Real.sin ψ)
  have h1 : slope β (G ψ / Real.sin ψ) ≤ 1 :=
    (slope_le hβ _).trans (by rw [div_le_one (by positivity)]; linarith)
  unfold rate
  rw [abs_of_nonneg (by positivity)]
  calc slope β (G ψ / Real.sin ψ) / θ * Real.sin ψ ≤ 1 / θ * 1 := by
        refine mul_le_mul ?_ (Real.sin_le_one ψ) hs (by positivity)
        gcongr
    _ = 1 / θ := mul_one _

/-- The inequality behind (8): multiply the inequality across the path by `S`, the one along the path by
`y`, and add. -/
theorem IsProfile.key {ψ W' k v u w E : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hG : IsProfile θ β ψT G)
    (hψ : ψ ∈ Icc 0 ψT) (hv : 0 ≤ v * A) (huw : u ^ 2 + w ^ 2 ≤ β ^ 2) (h1 : W' ≤ v * A * u)
    (h2 : E * k ≤ θ * (v * A * (w + 1))) :
    rate θ β ψ (G ψ) * k * E + G ψ * W' ≤ A * (v * Real.sin ψ) := by
  rcases hψ.1.eq_or_lt with h | h
  · subst h
    simp [rate, hG.zero]
  have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h (hψ.2.trans_lt hG.lt_pi)
  set y := G ψ / Real.sin ψ with hy
  have hGy : G ψ = y * Real.sin ψ := by rw [hy, div_mul_cancel₀ _ hs.ne']
  have hy0 : 0 ≤ y := div_nonneg (hG.pos ψ ⟨h, hψ.2.trans hG.lt_pi.le⟩).le hs.le
  have hy1 : y ≤ 1 / β := by
    rw [hy, div_le_iff₀ hs, one_div_mul_eq_div]
    rcases hψ.2.eq_or_lt with h' | h'
    · rw [h', hG.at_end]
    · exact (hG.lt ψ ⟨h, h'⟩).le
  have hS := slope_nonneg hβ y
  have h3 := key_le_one hβ hy0 hy1 huw
  have h4 : slope β y / θ * (E * k) ≤ slope β y * (v * A * (w + 1)) := by
    calc slope β y / θ * (E * k) ≤ slope β y / θ * (θ * (v * A * (w + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = slope β y * (v * A * (w + 1)) := by field_simp
  have h5 : slope β y / θ * (E * k) + y * W' ≤ v * A := by
    calc slope β y / θ * (E * k) + y * W' ≤ slope β y * (v * A * (w + 1)) + y * (v * A * u) :=
          add_le_add h4 (mul_le_mul_of_nonneg_left h1 hy0)
      _ = v * A * (u * y + (w + 1) * slope β y) := by ring
      _ ≤ v * A * 1 := mul_le_mul_of_nonneg_left h3 hv
      _ = v * A := mul_one _
  unfold rate
  rw [← hy, hGy]
  calc slope β y / θ * Real.sin ψ * k * E + y * Real.sin ψ * W' =
        (slope β y / θ * (E * k) + y * W') * Real.sin ψ := by ring
    _ ≤ v * A * Real.sin ψ := mul_le_mul_of_nonneg_right h5 hs.le
    _ = A * (v * Real.sin ψ) := by ring

/-- Steps 4 and 6, integrated: the weighted inequality from `a` to the end. -/
theorem IsPath.weighted (hθ : 0 < θ) (hβ : 0 < β) (hA : 0 ≤ A) (hG : IsProfile θ β ψT G)
    (path : IsPath θ β A x n W s a b) (h : 0 ≤ lookBack n ψT b a) :
    G ψT * W b - G (lookBack n ψT b a) * W a ≤
      A * ∫ t in a..b, s t * Real.sin (lookBack n ψT b t) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 path.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 path.le
  have hmono := path.lookBack_monotoneOn (ψT := ψT)
  have hcont := path.lookBack_continuousOn (ψT := ψT)
  have hmem : ∀ t ∈ Icc a b, lookBack n ψT b t ∈ Icc 0 ψT := fun t ht => by
    refine ⟨h.trans (hmono ha ht ht.1), ?_⟩
    have := hmono ht hb ht.2
    rwa [lookBack_end] at this
  have hmem' : ∀ t ∈ Icc a b, lookBack n ψT b t ∈ Icc 0 Real.pi := fun t ht =>
    ⟨(hmem t ht).1, (hmem t ht).2.trans hG.lt_pi.le⟩
  have hGac : AbsolutelyContinuousOnInterval (fun t => G (lookBack n ψT b t)) a b :=
    (hG.lipschitzOnWith hθ hβ).comp_absolutelyContinuousOnInterval
      (fun t ht => hmem' t (by rwa [uIcc_of_le path.le] at ht)) path.lookBack_ac
  have hac := hGac.fun_mul path.energy_ac
  have hint : IntervalIntegrable (fun t => A * (s t * Real.sin (lookBack n ψT b t))) volume a b := by
    refine IntervalIntegrable.const_mul (path.speed_integrable.mul_continuousOn ?_) A
    rw [uIcc_of_le path.le]
    exact Real.continuous_sin.comp_continuousOn hcont
  have hna : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have key := sub_le_integral_of_ae_deriv_le path.le hac hint (by
    filter_upwards [path.lookBack_hasDerivAt (ψT := ψT), ae_hasDerivAt_deriv path.energy_ac, path.key,
      hna, hnb] with t h1 h2 h3 hta htb ht
    have hI : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have h4 : HasDerivAt (fun t => G (lookBack n ψT b t))
        (rate θ β (lookBack n ψT b t) (G (lookBack n ψT b t)) * ‖deriv n t‖) t := by
      have h5 := (hG.deriv _ (hmem' t ht)).comp t ((h1 ht).hasDerivWithinAt (s := Icc a b))
        (fun r hr => hmem' r hr)
      exact h5.hasDerivAt (Icc_mem_nhds hI.1 hI.2)
    have h6 := h4.mul (h2 (by rwa [uIcc_of_le path.le]))
    obtain ⟨u, w, huw, hu, hw⟩ := h3 ht
    rw [show deriv (fun t => G (lookBack n ψT b t) * W t) t = _ from h6.deriv]
    exact hG.key hθ hβ (hmem t ht) (mul_nonneg (path.speed_nonneg t ht) hA) huw hu hw)
  rw [intervalIntegral.integral_const_mul] at key
  simp only [lookBack_end] at key
  exact key

end HillasLimit
