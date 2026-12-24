-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Path

/-!
# Chords of a path
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {θ β A ψT a b : ℝ} {G : ℝ → ℝ} {x n : ℝ → Space} {W s : ℝ → ℝ}

/-- If a function `f` is at most the component of the direction of flight along a unit vector `e`, the
integral of `f` along the path is at most the chord. -/
theorem IsPath.integral_le_chord (path : IsPath θ β A x n W s a b) {e : Space} (he : ‖e‖ = 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, f t ≤ ⟪e, n t⟫) :
    ∫ t in a..b, s t * f t ≤ ‖x b - x a‖ := by
  have hL : LipschitzWith ‖innerSL ℝ e‖₊ (innerSL ℝ e) := (innerSL ℝ e).lipschitz
  have hac : AbsolutelyContinuousOnInterval (fun t => ⟪e, x t⟫) a b :=
    hL.comp_absolutelyContinuousOnInterval path.position_ac
  have hd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun t => ⟪e, x t⟫) (s t * ⟪e, n t⟫) t := by
    filter_upwards [path.position_deriv] with t ht hmem
    rw [uIoc_of_le path.le] at hmem
    have h1 := (hasDerivAt_const t e).inner ℝ (ht (Ioc_subset_Icc_self hmem))
    simpa [real_inner_smul_right] using h1
  have h2 := integral_eq_sub_of_ae_hasDerivAt hac hd
  have h3 := intervalIntegrable_of_ae_hasDerivAt hac hd
  have h4 : IntervalIntegrable (fun t => s t * f t) volume a b :=
    path.speed_integrable.mul_continuousOn (by rwa [uIcc_of_le path.le])
  calc ∫ t in a..b, s t * f t ≤ ∫ t in a..b, s t * ⟪e, n t⟫ :=
        intervalIntegral.integral_mono_on path.le h4 h3 fun t ht =>
          mul_le_mul_of_nonneg_left (h t ht) (path.speed_nonneg t ht)
    _ = ⟪e, x b - x a⟫ := by rw [h2, inner_sub_right]
    _ ≤ ‖x b - x a‖ := by
        have := real_inner_le_norm e (x b - x a)
        rwa [he, one_mul] at this

/-- The turning between two points of the path bounds the angle between the directions of flight. -/
theorem IsPath.cos_le_inner (path : IsPath θ β A x n W s a b) {t r : ℝ} (ht : t ∈ Icc a b)
    (hr : r ∈ Icc a b) (h : |lookBack n ψT b t - lookBack n ψT b r| ≤ Real.pi) :
    Real.cos (lookBack n ψT b t - lookBack n ψT b r) ≤ ⟪n r, n t⟫ := by
  have aux {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hrt : r ≤ t)
      (h : |lookBack n ψT b t - lookBack n ψT b r| ≤ Real.pi) :
      Real.cos (lookBack n ψT b t - lookBack n ψT b r) ≤ ⟪n r, n t⟫ := by
    rw [path.lookBack_sub hr ht] at h ⊢
    exact cos_integral_le_inner hrt (ac_mono path.direction_ac hr.1 hrt ht.2)
      (fun u hu => path.unit u ⟨hr.1.trans hu.1, hu.2.trans ht.2⟩) ((le_abs_self _).trans h)
  rcases le_total r t with hrt | hrt
  · exact aux ht hr hrt h
  · rw [← Real.cos_neg, neg_sub, real_inner_comm]
    rw [abs_sub_comm] at h
    exact aux hr ht hrt h

/-- Step 5: a chord of the path. -/
theorem IsPath.chord (hψ : Real.pi / 2 ≤ ψT) (hψ' : ψT ≤ Real.pi)
    (path : IsPath θ β A x n W s a b) (h : 0 ≤ lookBack n ψT b a) :
    ∫ t in a..b, s t * Real.sin (lookBack n ψT b t) ≤ ‖x b - x a‖ := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 path.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 path.le
  have hmono := path.lookBack_monotoneOn (ψT := ψT)
  have hcont := path.lookBack_continuousOn (ψT := ψT)
  have hlow : ∀ t ∈ Icc a b, 0 ≤ lookBack n ψT b t := fun t ht => h.trans (hmono ha ht ht.1)
  have hup : ∀ t ∈ Icc a b, lookBack n ψT b t ≤ ψT := fun t ht => by
    have := hmono ht hb ht.2
    rwa [lookBack_end] at this
  have hsin : ContinuousOn (fun t => Real.sin (lookBack n ψT b t)) (Icc a b) :=
    Real.continuous_sin.comp_continuousOn hcont
  have hπ := Real.pi_pos
  rcases le_total (lookBack n ψT b a) (Real.pi / 2) with h1 | h1
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc path.le hcont
      (show Real.pi / 2 ∈ Icc (lookBack n ψT b a) (lookBack n ψT b b) from
        ⟨h1, by rw [lookBack_end]; exact hψ⟩)
    refine path.integral_le_chord (path.unit r hr) hsin fun t ht => ?_
    have h2 : |lookBack n ψT b t - lookBack n ψT b r| ≤ Real.pi := by
      rw [hr0, abs_le]
      constructor <;> linarith [hlow t ht, hup t ht]
    have h3 := path.cos_le_inner ht hr h2
    rwa [hr0, Real.cos_sub_pi_div_two] at h3
  · refine path.integral_le_chord (path.unit a ha) hsin fun t ht => ?_
    have h2 := hmono ha ht ht.1
    have h3 := hup t ht
    have h4 := path.cos_le_inner ht ha (ψT := ψT) (by
      rw [abs_le]
      constructor <;> linarith)
    refine le_trans ?_ h4
    rw [← Real.cos_sub_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- A path that turns by at most `2 η < π` is at most `2 R / cos η` long. -/
theorem IsPath.length_mul_cos_le {R η : ℝ} (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R) (hη : η ≤ Real.pi / 2)
    (h : ∫ t in a..b, ‖deriv n t‖ ≤ 2 * η) : (∫ t in a..b, s t) * Real.cos η ≤ 2 * R := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 path.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 path.le
  have hmono := path.lookBack_monotoneOn (ψT := 0)
  have hcont := path.lookBack_continuousOn (ψT := 0)
  have hsub := path.lookBack_sub (ψT := 0) ha hb
  have hle := hmono ha hb path.le
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc path.le hcont
    (show (lookBack n 0 b a + lookBack n 0 b b) / 2 ∈ Icc (lookBack n 0 b a) (lookBack n 0 b b) from
      ⟨by linarith, by linarith⟩)
  have h1 := path.integral_le_chord (path.unit r hr) (f := fun _ => Real.cos η) continuousOn_const
    fun t ht => by
      have h2 := hmono ha ht ht.1
      have h3 := hmono ht hb ht.2
      have h4 : |lookBack n 0 b t - lookBack n 0 b r| ≤ η := by
        rw [hr0, abs_le]
        constructor <;> linarith
      refine le_trans ?_ (path.cos_le_inner ht hr (h4.trans (by linarith [Real.pi_pos])))
      rw [← Real.cos_abs (lookBack n 0 b t - lookBack n 0 b r)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h4
  rw [intervalIntegral.integral_mul_const] at h1
  refine h1.trans ?_
  rw [← dist_eq_norm]
  exact region b hb a ha

/-- A path that turns by less than `π` is at most `√2` times as long as two diameters. -/
theorem IsPath.length_le {R : ℝ} (path : IsPath θ β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R)
    (h : ∫ t in a..b, ‖deriv n t‖ < Real.pi) : ∫ t in a..b, s t ≤ 4 * √2 * R := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 path.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 path.le
  have hmono := path.lookBack_monotoneOn (ψT := 0)
  have hcont := path.lookBack_continuousOn (ψT := 0)
  have hsub := path.lookBack_sub (ψT := 0) ha hb
  have hle := hmono ha hb path.le
  -- cut the path where half of the turning is done
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc path.le hcont
    (show (lookBack n 0 b a + lookBack n 0 b b) / 2 ∈ Icc (lookBack n 0 b a) (lookBack n 0 b b) from
      ⟨by linarith, by linarith⟩)
  have e1 := path.lookBack_sub (ψT := 0) ha hr
  have e2 := path.lookBack_sub (ψT := 0) hr hb
  have piece {a' b' : ℝ} (h0 : a ≤ a') (h1 : a' ≤ b') (h2 : b' ≤ b)
      (h3 : ∫ t in a'..b', ‖deriv n t‖ ≤ 2 * (Real.pi / 4)) : ∫ t in a'..b', s t ≤ 2 * √2 * R := by
    have h4 := (path.mono h0 h1 h2).length_mul_cos_le
      (fun t ht r hr => region t ⟨h0.trans ht.1, ht.2.trans h2⟩ r ⟨h0.trans hr.1, hr.2.trans h2⟩)
      (by linarith [Real.pi_pos]) h3
    rw [Real.cos_pi_div_four] at h4
    have h5 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h6 : 0 < √2 := by positivity
    have h7 := mul_le_mul_of_nonneg_right h4 h6.le
    have h8 : (∫ t in a'..b', s t) * (√2 / 2) * √2 = ∫ t in a'..b', s t := by
      rw [mul_assoc, div_mul_eq_mul_div, h5]
      ring
    linarith
  have p1 := piece le_rfl hr.1 hr.2 (by linarith)
  have p2 := piece hr.1 hr.2 le_rfl (by linarith)
  have hI : ∀ {u w : ℝ}, u ∈ Icc a b → w ∈ Icc a b → IntervalIntegrable s volume u w :=
    fun hu hw => path.speed_integrable.mono_set (by
      rw [uIcc_of_le path.le]
      exact uIcc_subset_Icc hu hw)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI ha hr) (hI hr hb)]
  linarith

end HillasLimit
