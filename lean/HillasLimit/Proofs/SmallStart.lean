-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.PathLimit

/-!
# Corollary 2.6 for a path
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {β A R a b : ℝ} {x n : ℝ → Space} {W s : ℝ → ℝ}

private lemma lipschitzOnWith_sqrt {k : ℝ} (hk : 0 < k) :
    LipschitzOnWith (Real.toNNReal (1 / (2 * √k))) Real.sqrt (Ici k) := by
  have hsqrt_pos : 0 < √k := Real.sqrt_pos.mpr hk
  intro u hu v hv
  rw [edist_dist, edist_dist]
  have hu0 : 0 ≤ u := le_trans (le_of_lt hk) hu
  have hv0 : 0 ≤ v := le_trans (le_of_lt hk) hv
  have hku : √k ≤ √u := Real.sqrt_le_sqrt hu
  have hkv : √k ≤ √v := Real.sqrt_le_sqrt hv
  have hsum_pos : 0 < √u + √v := by linarith
  have h_diff : |√u - √v| ≤ (1 / (2 * √k)) * |u - v| := by
    have hid : (√u - √v) * (√u + √v) = u - v := by
      have : (√u - √v) * (√u + √v) = √u ^ 2 - √v ^ 2 := by ring
      rw [this, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
    have habs : |√u - √v| * (√u + √v) = |u - v| := by
      rw [← hid, abs_mul, abs_of_pos hsum_pos]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
    calc |√u - √v| * (2 * √k) ≤ |√u - √v| * (√u + √v) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |u - v| := habs
  rw [Real.dist_eq, Real.dist_eq]
  have hc_nn : 0 ≤ 1 / (2 * √k) := by positivity
  calc ENNReal.ofReal |√u - √v|
      ≤ ENNReal.ofReal ((1 / (2 * √k)) * |u - v|) := ENNReal.ofReal_le_ofReal h_diff
    _ = ENNReal.ofReal (1 / (2 * √k)) * ENNReal.ofReal |u - v| :=
        ENNReal.ofReal_mul hc_nn
    _ = ↑(Real.toNNReal (1 / (2 * √k))) * ENNReal.ofReal |u - v| := by
        rw [ENNReal.ofReal]

private lemma abs_le_of_sq_add_sq_le {u w β : ℝ} (hβ : 0 ≤ β) (h : u ^ 2 + w ^ 2 ≤ β ^ 2) :
    u ≤ β := by
  nlinarith [sq_nonneg w, sq_nonneg (u - β)]

private lemma exists_quarter_ode_step {β A a r : ℝ} {W s ψ h : ℝ → ℝ}
    (hβ : 0 < β) (hA : 0 < A) (har : a < r)
    (hW_ac : AbsolutelyContinuousOnInterval W a r)
    (hh_ac : AbsolutelyContinuousOnInterval h a r)
    (hW_pos : ∀ t ∈ Icc a r, 0 < W t)
    (hh_pos : ∀ t ∈ Ioc a r, 0 < h t)
    (hh_zero : h a = 0)
    (hs_pos : ∀ t ∈ Icc a r, 0 < s t)
    (hsin_pos : ∀ t ∈ Icc a r, 0 < Real.sin (ψ t))
    (hh_deriv : ∀ᵐ t, t ∈ Icc a r → HasDerivAt h (s t * Real.sin (ψ t)) t)
    (hW_deriv : ∀ᵐ t, t ∈ Icc a r → deriv W t ≤ s t * A * β)
    (h_sin_sq_gt : ∀ t ∈ Icc a r, (1 + β) * (A * h t) < Real.sin (ψ t) ^ 2 * W t)
    (h_hr_lt : (1 + β) * (A * h r) < W r) :
    W r ≤ (1 + β) ^ 2 * W a := by
  set c := β * √A / √(1 + β) with hc_def
  have h1b_pos : 0 < 1 + β := by linarith
  have hc_pos : 0 < c := by positivity
  have hW_cont : ContinuousOn W (Icc a r) := by
    have hc := hW_ac.continuousOn
    rwa [uIcc_of_le (le_of_lt har)] at hc
  have hh_cont : ContinuousOn h (Icc a r) := by
    have hc := hh_ac.continuousOn
    rwa [uIcc_of_le (le_of_lt har)] at hc
  -- For every t₁ ∈ Ioc a r, c * √(h t₁) - √(W t₁) ≤ c * √(h r) - √(W r)
  have h_step : ∀ t₁ ∈ Ioc a r, √(W r) - √(W t₁) ≤ c * (√(h r) - √(h t₁)) := by
    intro t₁ ⟨hat₁, ht₁r⟩
    rcases eq_or_lt_of_le ht₁r with rfl | ht₁r_lt
    · simp
    -- Minimum of W on [t₁, r]
    have hW_cont_sub : ContinuousOn W (Icc t₁ r) :=
      hW_cont.mono (Icc_subset_Icc (le_of_lt hat₁) le_rfl)
    obtain ⟨tW, htW_mem, htW_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁r) hW_cont_sub
    have hkW_pos : 0 < W tW := hW_pos tW ⟨le_trans (le_of_lt hat₁) htW_mem.1, htW_mem.2⟩
    have hW_maps : MapsTo W (uIcc t₁ r) (Ici (W tW)) := by
      rw [uIcc_of_le ht₁r]
      exact fun t ht => htW_min ht
    have hW_ac_sub : AbsolutelyContinuousOnInterval W t₁ r :=
      ac_mono hW_ac (le_of_lt hat₁) ht₁r le_rfl
    have hsqrtW_ac : AbsolutelyContinuousOnInterval (fun t => √(W t)) t₁ r :=
      (lipschitzOnWith_sqrt hkW_pos).comp_absolutelyContinuousOnInterval hW_maps hW_ac_sub
    -- Minimum of h on [t₁, r]
    have hh_cont_sub : ContinuousOn h (Icc t₁ r) :=
      hh_cont.mono (Icc_subset_Icc (le_of_lt hat₁) le_rfl)
    obtain ⟨th, hth_mem, hth_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁r) hh_cont_sub
    have hkh_pos : 0 < h th := hh_pos th ⟨lt_of_lt_of_le hat₁ hth_mem.1, hth_mem.2⟩
    have hh_maps : MapsTo h (uIcc t₁ r) (Ici (h th)) := by
      rw [uIcc_of_le ht₁r]
      exact fun t ht => hth_min ht
    have hh_ac_sub : AbsolutelyContinuousOnInterval h t₁ r :=
      ac_mono hh_ac (le_of_lt hat₁) ht₁r le_rfl
    have hsqrth_ac : AbsolutelyContinuousOnInterval (fun t => √(h t)) t₁ r :=
      (lipschitzOnWith_sqrt hkh_pos).comp_absolutelyContinuousOnInterval hh_maps hh_ac_sub
    -- Difference function Φ t = c * √(h t) - √(W t) is AC on [t₁, r]
    set Φ : ℝ → ℝ := fun t => c * √(h t) - √(W t)
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₁ r :=
      (hsqrth_ac.const_smul c).sub hsqrtW_ac
    -- Show deriv Φ t ≥ 0 a.e. on [t₁, r]
    have hW_ae_diff : ∀ᵐ t, t ∈ uIcc t₁ r → HasDerivAt W (deriv W t) t :=
      ae_hasDerivAt_deriv hW_ac_sub
    have hΦ_deriv_nn : ∀ᵐ t, t ∈ Icc t₁ r → 0 ≤ deriv Φ t := by
      filter_upwards [hh_deriv, hW_deriv, hW_ae_diff] with t hhd hWd hWdiff ht
      have ht_ar : t ∈ Icc a r := ⟨le_trans (le_of_lt hat₁) ht.1, ht.2⟩
      have ht_oc : t ∈ Ioc a r := ⟨lt_of_lt_of_le hat₁ ht.1, ht.2⟩
      have hWt_pos : 0 < W t := hW_pos t ht_ar
      have hht_pos : 0 < h t := hh_pos t ht_oc
      have hdW : HasDerivAt W (deriv W t) t := by
        apply hWdiff
        rw [uIcc_of_le ht₁r]
        exact ht
      have hdh : HasDerivAt h (s t * Real.sin (ψ t)) t := hhd ht_ar
      have hdsqrtW : HasDerivAt (fun u => √(W u)) ((1 / (2 * √(W t))) * deriv W t) t :=
        (Real.hasDerivAt_sqrt (ne_of_gt hWt_pos)).comp t hdW
      have hdsqrth : HasDerivAt (fun u => √(h u))
          ((1 / (2 * √(h t))) * (s t * Real.sin (ψ t))) t :=
        (Real.hasDerivAt_sqrt (ne_of_gt hht_pos)).comp t hdh
      have hdΦ : HasDerivAt Φ
          (c * ((1 / (2 * √(h t))) * (s t * Real.sin (ψ t))) -
            (1 / (2 * √(W t))) * deriv W t) t :=
        (hdsqrth.const_mul c).sub hdsqrtW
      rw [hdΦ.deriv]
      -- Now prove the algebraic inequality
      have h_ineq1 : (1 / (2 * √(W t))) * deriv W t ≤ (1 / (2 * √(W t))) * (s t * A * β) :=
        mul_le_mul_of_nonneg_left (hWd ht_ar) (by positivity)
      -- Show sin(ψ t) / √(h t) ≥ √((1 + β) * A) / √(W t)
      have h_sin_sq := h_sin_sq_gt t ht_ar
      have h_sqrt_sin : √((1 + β) * (A * h t)) ≤ Real.sin (ψ t) * √(W t) := by
        have h1 : √((1 + β) * (A * h t)) ≤ √(Real.sin (ψ t) ^ 2 * W t) :=
          Real.sqrt_le_sqrt (le_of_lt h_sin_sq)
        have h2 : √(Real.sin (ψ t) ^ 2 * W t) = Real.sin (ψ t) * √(W t) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (hsin_pos t ht_ar))]
        rwa [h2] at h1
      have h_sqrt_split : √((1 + β) * (A * h t)) = √(1 + β) * √A * √(h t) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt h1b_pos)]
      rw [h_sqrt_split] at h_sqrt_sin
      -- Multiply c * ((1 / (2 * √(h t))) * (s t * sin (ψ t)))
      have h_lhs_ge : (1 / (2 * √(W t))) * (s t * A * β) ≤
          c * ((1 / (2 * √(h t))) * (s t * Real.sin (ψ t))) := by
        rw [hc_def]
        have hsqrt_h_pos : 0 < √(h t) := Real.sqrt_pos.mpr hht_pos
        have hsqrt_W_pos : 0 < √(W t) := Real.sqrt_pos.mpr hWt_pos
        have hsqrt_1b_pos : 0 < √(1 + β) := Real.sqrt_pos.mpr h1b_pos
        have hsqrt_A_sq : √A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
        have h1 : (1 / (2 * √(W t))) * (s t * A * β) =
            (β * √A * s t) * (√A * √(1 + β) * √(h t)) /
              (2 * √(1 + β) * √(h t) * √(W t)) := by
          field_simp
          rw [hsqrt_A_sq]
        have h2 : (β * √A / √(1 + β)) * ((1 / (2 * √(h t))) * (s t * Real.sin (ψ t))) =
            (β * √A * s t) * (Real.sin (ψ t) * √(W t)) /
              (2 * √(1 + β) * √(h t) * √(W t)) := by
          field_simp
        rw [h1, h2]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by have := hs_pos t ht_ar; positivity)
        linarith [h_sqrt_sin]
      linarith
    have h_mono := le_of_ae_deriv_nonneg ht₁r hΦ_ac hΦ_deriv_nn
    dsimp [Φ] at h_mono
    linarith
  -- Pass to limit t₁ → a⁺ along sequence a + (r - a) / (n + 2)
  have h_lim_ineq : √(W r) - √(W a) ≤ c * √(h r) := by
    let seq : ℕ → ℝ := fun k => a + (r - a) / ((k : ℝ) + 2)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Ioc a r := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      constructor
      · dsimp [seq]
        have : 0 < (r - a) / ((k : ℝ) + 2) := div_pos (by linarith) hk_pos
        linarith
      · dsimp [seq]
        have : (r - a) / ((k : ℝ) + 2) ≤ r - a := div_le_self (by linarith) hk_ge
        linarith
    have hseq_tendsto : Tendsto seq atTop (𝓝 a) := by
      have h_inv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      have h_div : Tendsto (fun k : ℕ => (r - a) / ((k : ℝ) + 2)) atTop (𝓝 ((r - a) * 0)) := by
        simpa only [div_eq_mul_inv] using h_inv.const_mul (r - a)
      have h_add : Tendsto seq atTop (𝓝 (a + (r - a) * 0)) :=
        tendsto_const_nhds.add h_div
      simpa using h_add
    have hseq_tendsto_nhdsWithin : Tendsto seq atTop (𝓝[Icc a r] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
        (Eventually.of_forall fun k => Ioc_subset_Icc_self (hseq_mem k))
    have h_cont_lhs : ContinuousWithinAt (fun t => √(W r) - √(W t)) (Icc a r) a :=
      continuousWithinAt_const.sub
        (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (hW_cont a ⟨le_rfl, le_of_lt har⟩))
    have h_cont_rhs : ContinuousWithinAt (fun t => c * (√(h r) - √(h t))) (Icc a r) a :=
      continuousWithinAt_const.mul (continuousWithinAt_const.sub
        (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (hh_cont a ⟨le_rfl, le_of_lt har⟩)))
    have h_tendsto_lhs : Tendsto (fun k => √(W r) - √(W (seq k))) atTop (𝓝 (√(W r) - √(W a))) :=
      h_cont_lhs.tendsto.comp hseq_tendsto_nhdsWithin
    have h_tendsto_rhs : Tendsto (fun k => c * (√(h r) - √(h (seq k)))) atTop
        (𝓝 (c * (√(h r) - √(h a)))) :=
      h_cont_rhs.tendsto.comp hseq_tendsto_nhdsWithin
    have h_ev : ∀ᶠ k in atTop, √(W r) - √(W (seq k)) ≤ c * (√(h r) - √(h (seq k))) :=
      Eventually.of_forall fun k => h_step (seq k) (hseq_mem k)
    have h_le := le_of_tendsto_of_tendsto h_tendsto_lhs h_tendsto_rhs h_ev
    rw [hh_zero, Real.sqrt_zero, sub_zero] at h_le
    exact h_le
  -- Use (1 + β) * (A * h r) < W r
  have h_chr_le : c * √(h r) ≤ β / (1 + β) * √(W r) := by
    have h_sqrt_hr : √(1 + β) * √A * √(h r) ≤ √(W r) := by
      have h1 : √((1 + β) * (A * h r)) ≤ √(W r) := Real.sqrt_le_sqrt (le_of_lt h_hr_lt)
      have h2 : √((1 + β) * (A * h r)) = √(1 + β) * √A * √(h r) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt h1b_pos)]
      rwa [h2] at h1
    rw [hc_def]
    have hsqrt_1b_pos : 0 < √(1 + β) := Real.sqrt_pos.mpr h1b_pos
    have hsqrt_1b_sq : √(1 + β) ^ 2 = 1 + β := Real.sq_sqrt (le_of_lt h1b_pos)
    have h_id1 : β * √A / √(1 + β) * √(h r) =
        β * (√(1 + β) * √A * √(h r)) / (1 + β) := by
      field_simp
      rw [hsqrt_1b_sq]
    rw [h_id1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_hr (le_of_lt hβ))
      (le_of_lt h1b_pos)
  have h_sqrt_Wr : √(W r) ≤ (1 + β) * √(W a) := by
    have h1 : √(W r) - √(W a) ≤ β / (1 + β) * √(W r) := le_trans h_lim_ineq h_chr_le
    have h2 : (1 - β / (1 + β)) * √(W r) ≤ √(W a) := by linarith
    have h3 : 1 - β / (1 + β) = 1 / (1 + β) := by
      field_simp
      ring
    rw [h3, one_div_mul_eq_div, div_le_iff₀ h1b_pos, mul_comm] at h2
    exact h2
  have h_sq := mul_self_le_mul_self (Real.sqrt_nonneg (W r)) h_sqrt_Wr
  have hWr_nn : 0 ≤ W r := le_of_lt (hW_pos r ⟨le_of_lt har, le_rfl⟩)
  have hWa_nn : 0 ≤ W a := le_of_lt (hW_pos a ⟨le_rfl, le_of_lt har⟩)
  have h_lhs : √(W r) * √(W r) = W r := Real.mul_self_sqrt hWr_nn
  have h_rhs : ((1 + β) * √(W a)) * ((1 + β) * √(W a)) = (1 + β) ^ 2 * W a := by
    calc ((1 + β) * √(W a)) * ((1 + β) * √(W a))
        = (1 + β) ^ 2 * (√(W a) * √(W a)) := by ring
      _ = (1 + β) ^ 2 * W a := by rw [Real.mul_self_sqrt hWa_nn]
  linarith

/-- Steps 1 and 2 in the proof of Corollary 2.6. If `W b > K A R`, the path has a point `r` where it has
lost at most the factor `(1 + β)²`, and from which on it turns by at most `ψT - π/2`. -/
theorem IsPath.exists_quarter (hβ : 0 < β) (hA : 0 < A) (path : IsPath 1 β A x n W s a b)
    (positive : ∀ t ∈ Icc a b, 0 < W t) (moving : ∀ t ∈ Icc a b, 0 < s t)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R)
    (large : limitConstant β * (A * R) < W b) :
    ∃ r ∈ Icc a b, W r ≤ (1 + β) ^ 2 * W a ∧
      ∫ t in r..b, ‖deriv n t‖ ≤ endAngle 1 β - Real.pi / 2 := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile zero_lt_one hβ
  have hend : endAngle 1 β = ψT := hG.endAngle_eq zero_lt_one hβ
  have hK_eq : limitConstant β = 2 / G ψT := hG.massConstant_eq zero_lt_one hβ
  have hGψT_pos : 0 < G ψT :=
    hG.pos ψT ⟨by linarith [Real.pi_pos, hG.half_pi_lt], le_of_lt hG.lt_pi⟩
  have h2AR_lt : 2 * (A * R) < G ψT * W b := by
    have : 2 / G ψT * (A * R) < W b := by rwa [← hK_eq]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hGψT_pos] at this
    linarith
  set ψ : ℝ → ℝ := lookBack n ψT b
  -- Step 1: ψ a > 0
  have hψa_pos : 0 < ψ a := by
    by_contra h_le
    push_neg at h_le
    have h_turn : endAngle 1 β ≤ ∫ t in a..b, ‖deriv n t‖ := by
      rw [hend]
      dsimp [ψ, lookBack] at h_le
      linarith
    have h_lim := path.limit_of_turning zero_lt_one hβ (le_of_lt hA) region h_turn
    change W b ≤ limitConstant β * (A * R) at h_lim
    linarith
  -- Properties of ψ on [a, b]
  have hψ_eq : ∀ t ∈ Icc a b, ψ t = ψ a + ∫ u in a..t, ‖deriv n u‖ := by
    intro t ht
    dsimp [ψ, lookBack]
    have hint := intervalIntegral.integral_add_adjacent_intervals
      (path.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩) (by rw [uIcc_of_le path.le]; exact ht)))
      (path.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ht) (by rw [uIcc_of_le path.le]; exact ⟨path.le, le_rfl⟩)))
    linarith
  have hψ_mono : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → ψ t₁ ≤ ψ t₂ := by
    intro t₁ ht₁ t₂ ht₂ h12
    rw [hψ_eq t₁ ht₁, hψ_eq t₂ ht₂]
    have hint := intervalIntegral.integral_add_adjacent_intervals
      (path.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩) (by rw [uIcc_of_le path.le]; exact ht₁)))
      (path.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ht₁) (by rw [uIcc_of_le path.le]; exact ht₂)))
    have hnn : 0 ≤ ∫ u in t₁..t₂, ‖deriv n u‖ :=
      intervalIntegral.integral_nonneg h12 (fun _ _ => norm_nonneg _)
    linarith
  have hψb : ψ b = ψT := by
    dsimp [ψ, lookBack]
    rw [intervalIntegral.integral_same, sub_zero]
  have hψ_pos : ∀ t ∈ Icc a b, 0 < ψ t := fun t ht =>
    lt_of_lt_of_le hψa_pos (hψ_mono a ⟨le_rfl, path.le⟩ t ht ht.1)
  have hψ_le_ψT : ∀ t ∈ Icc a b, ψ t ≤ ψT := fun t ht =>
    hψb ▸ hψ_mono t ht b ⟨path.le, le_rfl⟩ ht.2
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    have hF_ac : AbsolutelyContinuousOnInterval (fun t => ∫ u in a..t, ‖deriv n u‖) a b :=
      absolutelyContinuousOnInterval_integral path.turning_integrable
        (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩)
    have hF_cont : ContinuousOn (fun t => ∫ u in a..t, ‖deriv n u‖) (Icc a b) := by
      have hc := hF_ac.continuousOn
      rwa [uIcc_of_le path.le] at hc
    have h_add : ContinuousOn (fun t => ψ a + ∫ u in a..t, ‖deriv n u‖) (Icc a b) :=
      continuousOn_const.add hF_cont
    exact h_add.congr (fun t ht => hψ_eq t ht)
  -- Case 1: ψ a > π / 2
  rcases lt_or_ge (Real.pi / 2) (ψ a) with h_gt | h_le_half
  · refine ⟨a, ⟨le_rfl, path.le⟩, ?_, ?_⟩
    · have hWa_pos : 0 < W a := positive a ⟨le_rfl, path.le⟩
      have h1b : 1 ≤ (1 + β) ^ 2 := by nlinarith
      nlinarith
    · rw [hend]
      dsimp [ψ, lookBack] at h_gt
      linarith
  -- Case 2: ψ a ≤ π / 2, find r ∈ [a, b] with ψ r = π / 2
  have h_half_mem : Real.pi / 2 ∈ Icc (ψ a) (ψ b) := by
    rw [hψb]
    exact ⟨h_le_half, le_of_lt hG.half_pi_lt⟩
  obtain ⟨r, hr_mem, hψr⟩ := intermediate_value_Icc path.le hψ_cont h_half_mem
  refine ⟨r, hr_mem, ?_, ?_⟩
  swap
  · rw [hend]
    dsimp [ψ, lookBack] at hψr
    linarith
  -- If r = a, W r = W a ≤ (1 + β)^2 * W a trivially
  rcases eq_or_lt_of_le hr_mem.1 with rfl | har
  · have hWa_pos : 0 < W a := positive a ⟨le_rfl, path.le⟩
    have h1b : 1 ≤ (1 + β) ^ 2 := by nlinarith
    nlinarith
  -- Now a < r and ψ r = π / 2. Define h(t) = ∫_a^t s * sin ψ
  have h_integrand_cont_sin : ContinuousOn (fun t => Real.sin (ψ t)) (Icc a b) :=
    Real.continuous_sin.comp_continuousOn hψ_cont
  have h_integrand_int : IntervalIntegrable (fun t => s t * Real.sin (ψ t)) volume a b := by
    have h_bdd : ∃ C, ∀ t ∈ Icc a b, ‖Real.sin (ψ t)‖ ≤ C :=
      ⟨1, fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
    have hs_int := path.speed_integrable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le path.le] at hs_int ⊢
    have h_prod : IntegrableOn (fun t => Real.sin (ψ t) * s t) (Icc a b) volume :=
      hs_int.bdd_mul (h_integrand_cont_sin.aestronglyMeasurable measurableSet_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => h_bdd.choose_spec t ht))
    exact h_prod.congr_fun (fun t _ => mul_comm _ _) measurableSet_Icc
  set h : ℝ → ℝ := fun t => ∫ u in a..t, s u * Real.sin (ψ u)
  -- Show A * h t < G(ψ t) * W t for all t ∈ [a, b]
  have h_Ah_lt : ∀ t ∈ Icc a b, A * h t < G (ψ t) * W t := by
    intro t ht
    have path_tb : IsPath 1 β A x n W s t b := path.mono ht.1 ht.2 le_rfl
    have h_wt := path_tb.weighted zero_lt_one hβ (le_of_lt hA) hG (le_of_lt (hψ_pos t ht))
    have h_ch := path.chord (le_of_lt hG.half_pi_lt) (le_of_lt hG.lt_pi)
      (le_of_lt (hψ_pos a ⟨le_rfl, path.le⟩))
    have h_ch_2R : ∫ u in a..b, s u * Real.sin (ψ u) ≤ 2 * R := by
      calc ∫ u in a..b, s u * Real.sin (ψ u)
          ≤ ‖x b - x a‖ := h_ch
        _ = dist (x b) (x a) := (dist_eq_norm _ _).symm
        _ ≤ 2 * R := region b ⟨path.le, le_rfl⟩ a ⟨le_rfl, path.le⟩
    have hint_split := intervalIntegral.integral_add_adjacent_intervals
      (h_integrand_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩) (by rw [uIcc_of_le path.le]; exact ht)))
      (h_integrand_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ht) (by rw [uIcc_of_le path.le]; exact ⟨path.le, le_rfl⟩)))
    have hA_sum : A * h t + A * ∫ u in t..b, s u * Real.sin (ψ u) ≤ 2 * (A * R) := by
      have : h t + ∫ u in t..b, s u * Real.sin (ψ u) ≤ 2 * R := by linarith
      have := mul_le_mul_of_nonneg_left this (le_of_lt hA)
      linarith
    linarith
  -- Bound G(ψ t) ≤ sin²(ψ t) / (1 + β) on [a, r]
  have hG_le_sin_sq : ∀ t ∈ Icc a r, G (ψ t) ≤ Real.sin (ψ t) ^ 2 / (1 + β) := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ht.1, le_trans ht.2 hr_mem.2⟩
    have hψt_pos : 0 < ψ t := hψ_pos t ht_ab
    have hψt_le : ψ t ≤ Real.pi / 2 := hψr ▸ hψ_mono t ht_ab r hr_mem ht.2
    have hψt_mem : ψ t ∈ Icc 0 Real.pi := ⟨le_of_lt hψt_pos, by linarith [Real.pi_pos]⟩
    have h1 := hG.le_one_sub_cos zero_lt_one hβ hψt_mem
    rw [one_mul] at h1
    have hcos_nn : 0 ≤ Real.cos (ψ t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψt_le⟩
    have hcos_le : Real.cos (ψ t) ≤ 1 := Real.cos_le_one _
    have h_cos_ineq : 1 - Real.cos (ψ t) ≤ Real.sin (ψ t) ^ 2 := by
      have hsq : Real.sin (ψ t) ^ 2 + Real.cos (ψ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      nlinarith
    exact le_trans h1 (div_le_div_of_nonneg_right h_cos_ineq (by linarith))
  -- Positivity of sin(ψ t) and h(t) on [a, r] / (a, r]
  have hsin_pos_ar : ∀ t ∈ Icc a r, 0 < Real.sin (ψ t) := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ht.1, le_trans ht.2 hr_mem.2⟩
    have hψt_pos : 0 < ψ t := hψ_pos t ht_ab
    have hψt_le : ψ t ≤ Real.pi / 2 := hψr ▸ hψ_mono t ht_ab r hr_mem ht.2
    exact Real.sin_pos_of_pos_of_lt_pi hψt_pos (by linarith [Real.pi_pos])
  have hh_ac_ab : AbsolutelyContinuousOnInterval h a b :=
    absolutelyContinuousOnInterval_integral h_integrand_int
      (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩)
  have hh_ac_ar : AbsolutelyContinuousOnInterval h a r :=
    ac_mono hh_ac_ab le_rfl (le_of_lt har) hr_mem.2
  -- Show h is strictly positive on (a, r]
  have hh_pos : ∀ t ∈ Ioc a r, 0 < h t := by
    intro t ⟨hat, htr⟩
    have ht_ab : t ∈ Icc a b := ⟨le_of_lt hat, le_trans htr hr_mem.2⟩
    have hsin_mono : ∀ u ∈ Icc a t, Real.sin (ψ a) ≤ Real.sin (ψ u) := by
      intro u hu
      have hu_ab : u ∈ Icc a b := ⟨hu.1, le_trans hu.2 ht_ab.2⟩
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · exact hψr ▸ hψ_mono u hu_ab r hr_mem (le_trans hu.2 htr)
      · exact hψ_mono a ⟨le_rfl, path.le⟩ u hu_ab hu.1
    have hsin_a_pos : 0 < Real.sin (ψ a) := hsin_pos_ar a ⟨le_rfl, le_of_lt har⟩
    have hs_int_at : IntervalIntegrable s volume a t :=
      (path.mono le_rfl (le_of_lt hat) ht_ab.2).speed_integrable
    have hs_pos_int : 0 < ∫ u in a..t, s u := by
      have hs_cont_or_pos : ∀ u ∈ Icc a t, 0 < s u :=
        fun u hu => moving u ⟨hu.1, le_trans hu.2 ht_ab.2⟩
      rw [intervalIntegral.integral_of_le (le_of_lt hat)]
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioc a t ⊆ Function.support s ∩ Ioc a t :=
          fun u hu => ⟨ne_of_gt (hs_cont_or_pos u ⟨le_of_lt hu.1, hu.2⟩), hu⟩
        rw [Measure.restrict_apply' measurableSet_Ioc]
        have hvol : (0 : ENNReal) < volume (Ioc a t) := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact lt_of_lt_of_le hvol (measure_mono hsub)
      · exact ae_restrict_of_forall_mem measurableSet_Ioc
          (fun u hu => le_of_lt (hs_cont_or_pos u ⟨le_of_lt hu.1, hu.2⟩))
      · exact hs_int_at.1
    have h_int_mono : Real.sin (ψ a) * ∫ u in a..t, s u ≤ h t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (le_of_lt hat)
      · exact hs_int_at.const_mul _
      · exact h_integrand_int.mono_set
          (uIcc_subset_uIcc (by rw [uIcc_of_le path.le]; exact ⟨le_rfl, path.le⟩)
            (by rw [uIcc_of_le path.le]; exact ht_ab))
      · intro u hu
        have hsu : 0 ≤ s u := le_of_lt (moving u ⟨hu.1, le_trans hu.2 ht_ab.2⟩)
        have hsinu := hsin_mono u hu
        nlinarith
    exact lt_of_lt_of_le (mul_pos hsin_a_pos hs_pos_int) h_int_mono
  have path_ar : IsPath 1 β A x n W s a r := path.mono le_rfl (le_of_lt har) hr_mem.2
  have hW_deriv_ar : ∀ᵐ t, t ∈ Icc a r → deriv W t ≤ s t * A * β := by
    filter_upwards [path_ar.key] with t ht hmem
    obtain ⟨u, w, huw, hdu, _⟩ := ht hmem
    have hu : u ≤ β := abs_le_of_sq_add_sq_le (le_of_lt hβ) huw
    have hsA : 0 ≤ s t * A := mul_nonneg (path_ar.speed_nonneg t hmem) (le_of_lt hA)
    exact le_trans hdu (mul_le_mul_of_nonneg_left hu hsA)
  have h_sin_sq_gt : ∀ t ∈ Icc a r, (1 + β) * (A * h t) < Real.sin (ψ t) ^ 2 * W t := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ht.1, le_trans ht.2 hr_mem.2⟩
    have h1 := h_Ah_lt t ht_ab
    have h2 := hG_le_sin_sq t ht
    have hWt_pos : 0 < W t := positive t ht_ab
    have h3 : G (ψ t) * W t ≤ Real.sin (ψ t) ^ 2 / (1 + β) * W t :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hWt_pos)
    have h4 : A * h t < Real.sin (ψ t) ^ 2 * W t / (1 + β) := by
      rw [div_mul_eq_mul_div] at h3
      exact lt_of_lt_of_le h1 h3
    rw [lt_div_iff₀ (by linarith), mul_comm _ (1 + β)] at h4
    exact h4
  have h_hr_lt : (1 + β) * (A * h r) < W r := by
    have h1 := h_sin_sq_gt r ⟨le_of_lt har, le_rfl⟩
    rw [hψr, Real.sin_pi_div_two, one_pow, one_mul] at h1
    exact h1
  have hh_deriv : ∀ᵐ t, t ∈ Icc a r → HasDerivAt h (s t * Real.sin (ψ t)) t := by
    have hae := h_integrand_int.ae_hasDerivAt_integral
    filter_upwards [hae] with t ht hmem
    have ht_uIcc : t ∈ uIcc a b := by
      rw [uIcc_of_le path.le]
      exact ⟨hmem.1, le_trans hmem.2 hr_mem.2⟩
    have ha_uIcc : a ∈ uIcc a b := by
      rw [uIcc_of_le path.le]
      exact ⟨le_rfl, path.le⟩
    exact ht ht_uIcc a ha_uIcc
  exact exists_quarter_ode_step hβ hA har path_ar.energy_ac hh_ac_ar
    (fun t ht => positive t ⟨ht.1, le_trans ht.2 hr_mem.2⟩) hh_pos intervalIntegral.integral_same
    (fun t ht => moving t ⟨ht.1, le_trans ht.2 hr_mem.2⟩) hsin_pos_ar
    hh_deriv hW_deriv_ar h_sin_sq_gt h_hr_lt

/-- Step 3 in the proof of Corollary 2.6, the length of the rest. -/
theorem IsPath.rest_le {r : ℝ} (hβ : 0 < β) (hA : 0 < A) (path : IsPath 1 β A x n W s a b)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R) (hr : r ∈ Icc a b)
    (h : ∫ t in r..b, ‖deriv n t‖ ≤ endAngle 1 β - Real.pi / 2) :
    W b ≤ W r + 2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) * (A * R) := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile zero_lt_one hβ
  have hend : endAngle 1 β = ψT := hG.endAngle_eq zero_lt_one hβ
  rw [hend] at h ⊢
  set η := (ψT - Real.pi / 2) / 2 with hη_def
  have hη_pos : 0 < η := by rw [hη_def]; linarith [hG.half_pi_lt]
  have hη_lt : η < Real.pi / 4 := by rw [hη_def]; linarith [hG.lt_pi]
  have hcos_pos : 0 < Real.cos η := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have path_rb : IsPath 1 β A x n W s r b := path.mono hr.1 hr.2 le_rfl
  set F : ℝ → ℝ := fun t => ∫ u in r..t, ‖deriv n u‖ with hF_def
  have hF_ac : AbsolutelyContinuousOnInterval F r b :=
    absolutelyContinuousOnInterval_integral path_rb.turning_integrable
      (by rw [uIcc_of_le hr.2]; exact left_mem_Icc.mpr hr.2)
  have hF_cont : ContinuousOn F (Icc r b) := by
    have hc := hF_ac.continuousOn
    rwa [uIcc_of_le hr.2] at hc
  have hFr : F r = 0 := intervalIntegral.integral_same
  have hFb_nonneg : 0 ≤ F b :=
    intervalIntegral.integral_nonneg hr.2 (fun t _ => norm_nonneg _)
  have h_half_mem : F b / 2 ∈ Icc (F r) (F b) := by
    rw [hFr]; constructor <;> linarith
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hr.2 hF_cont h_half_mem
  have hr₁_ab : r₁ ∈ Icc a b := ⟨le_trans hr.1 hr₁_mem.1, hr₁_mem.2⟩
  set e := n r₁
  have hFb_le : F b ≤ 2 * η := by
    rw [hF_def, hη_def]
    linarith
  have h_inner : ∀ t ∈ Icc r b, Real.cos η ≤ ⟪n t, e⟫ := by
    intro t ht
    rcases le_total t r₁ with htr₁ | hr₁t
    · have hint_add := intervalIntegral.integral_add_adjacent_intervals
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact ⟨le_rfl, hr.2⟩) (by rw [uIcc_of_le hr.2]; exact ht)))
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact ht) (by rw [uIcc_of_le hr.2]; exact hr₁_mem)))
      have hFt_nonneg : 0 ≤ F t :=
        intervalIntegral.integral_nonneg ht.1 (fun u _ => norm_nonneg _)
      have h_turn_le_η : ∫ u in t..r₁, ‖deriv n u‖ ≤ η := by
        have : F t + ∫ u in t..r₁, ‖deriv n u‖ = F r₁ := hint_add
        linarith
      have h_turn_nonneg : 0 ≤ ∫ u in t..r₁, ‖deriv n u‖ :=
        intervalIntegral.integral_nonneg htr₁ (fun u _ => norm_nonneg _)
      have h_turn_le_pi : ∫ u in t..r₁, ‖deriv n u‖ ≤ Real.pi := by
        linarith [Real.pi_pos]
      have h_cos := cos_integral_le_inner htr₁
        (ac_mono path.direction_ac (le_trans hr.1 ht.1) htr₁ hr₁_mem.2)
        (fun u hu => path.unit u ⟨le_trans hr.1 (le_trans ht.1 hu.1), le_trans hu.2 hr₁_mem.2⟩)
        h_turn_le_pi
      have h_cos_anti : Real.cos η ≤ Real.cos (∫ u in t..r₁, ‖deriv n u‖) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h_turn_nonneg (by linarith) h_turn_le_η
      exact le_trans h_cos_anti h_cos
    · have hint_add := intervalIntegral.integral_add_adjacent_intervals
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact ⟨le_rfl, hr.2⟩) (by rw [uIcc_of_le hr.2]; exact hr₁_mem)))
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact hr₁_mem) (by rw [uIcc_of_le hr.2]; exact ht)))
      have h_rest_nonneg : 0 ≤ ∫ u in t..b, ‖deriv n u‖ :=
        intervalIntegral.integral_nonneg ht.2 (fun u _ => norm_nonneg _)
      have hint_add2 := intervalIntegral.integral_add_adjacent_intervals
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact ⟨le_rfl, hr.2⟩) (by rw [uIcc_of_le hr.2]; exact ht)))
        (path_rb.turning_integrable.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hr.2]; exact ht) (by rw [uIcc_of_le hr.2]; exact ⟨hr.2, le_rfl⟩)))
      have h_turn_le_η : ∫ u in r₁..t, ‖deriv n u‖ ≤ η := by
        have h1 : F r₁ + ∫ u in r₁..t, ‖deriv n u‖ = F t := hint_add
        have h2 : F t + ∫ u in t..b, ‖deriv n u‖ = F b := hint_add2
        linarith
      have h_turn_nonneg : 0 ≤ ∫ u in r₁..t, ‖deriv n u‖ :=
        intervalIntegral.integral_nonneg hr₁t (fun u _ => norm_nonneg _)
      have h_turn_le_pi : ∫ u in r₁..t, ‖deriv n u‖ ≤ Real.pi := by
        linarith [Real.pi_pos]
      have h_cos := cos_integral_le_inner hr₁t
        (ac_mono path.direction_ac hr₁_ab.1 hr₁t ht.2)
        (fun u hu => path.unit u ⟨le_trans hr₁_ab.1 hu.1, le_trans hu.2 ht.2⟩)
        h_turn_le_pi
      rw [real_inner_comm] at h_cos
      have h_cos_anti : Real.cos η ≤ Real.cos (∫ u in r₁..t, ‖deriv n u‖) :=
        Real.cos_le_cos_of_nonneg_of_le_pi h_turn_nonneg (by linarith) h_turn_le_η
      exact le_trans h_cos_anti h_cos
  have h_proj_ac : AbsolutelyContinuousOnInterval (fun t => ⟪x t, e⟫) r b := by
    have hlip : LipschitzWith 1 (fun v : Space => ⟪v, e⟫) := by
      intro v₁ v₂
      rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, Real.dist_eq, ← inner_sub_left]
      have h1 : |⟪v₁ - v₂, e⟫| ≤ ‖v₁ - v₂‖ * ‖e‖ := abs_real_inner_le_norm (v₁ - v₂) e
      rw [path.unit r₁ hr₁_ab, mul_one, ← dist_eq_norm] at h1
      exact ENNReal.ofReal_le_ofReal h1
    exact hlip.comp_absolutelyContinuousOnInterval path_rb.position_ac
  have h_proj_deriv : ∀ᵐ t, t ∈ uIoc r b → HasDerivAt (fun u => ⟪x u, e⟫) (s t * ⟪n t, e⟫) t := by
    filter_upwards [path_rb.position_deriv] with t ht hmem
    rw [uIoc_of_le hr.2] at hmem
    have hd := ht ⟨le_of_lt hmem.1, hmem.2⟩
    have hd' : HasDerivAt (fun u => ⟪x u, e⟫) (⟪x t, (0 : Space)⟫ + ⟪s t • n t, e⟫) t :=
      HasDerivAt.inner ℝ hd (hasDerivAt_const t e)
    rw [inner_zero_right, zero_add, real_inner_smul_left] at hd'
    exact hd'
  have h_ftc : ∫ t in r..b, s t * ⟪n t, e⟫ = ⟪x b, e⟫ - ⟪x r, e⟫ :=
    integral_eq_sub_of_ae_hasDerivAt h_proj_ac h_proj_deriv
  have h_int_s_cos : Real.cos η * ∫ t in r..b, s t ≤ ∫ t in r..b, s t * ⟪n t, e⟫ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hr.2
    · exact path_rb.speed_integrable.const_mul (Real.cos η)
    · exact intervalIntegrable_of_ae_hasDerivAt h_proj_ac h_proj_deriv
    · intro t ht
      have hs : 0 ≤ s t := path_rb.speed_nonneg t ht
      have hi : Real.cos η ≤ ⟪n t, e⟫ := h_inner t ht
      nlinarith
  have h_diff_le : ⟪x b, e⟫ - ⟪x r, e⟫ ≤ 2 * R := by
    rw [← inner_sub_left]
    calc ⟪x b - x r, e⟫ ≤ ‖x b - x r‖ * ‖e‖ := real_inner_le_norm (x b - x r) e
      _ = dist (x b) (x r) * 1 := by rw [dist_eq_norm, path.unit r₁ hr₁_ab]
      _ ≤ 2 * R := by rw [mul_one]; exact region b ⟨path.le, le_rfl⟩ r hr
  have h_int_s_le : ∫ t in r..b, s t ≤ 2 * R / Real.cos η := by
    rw [le_div_iff₀ hcos_pos]
    linarith
  have hW_sub : W b - W r ≤ ∫ t in r..b, s t * A * β := by
    apply sub_le_integral_of_ae_deriv_le hr.2 path_rb.energy_ac
    · exact (path_rb.speed_integrable.mul_const A).mul_const β
    · filter_upwards [path_rb.key] with t ht hmem
      obtain ⟨u, w, huw, hdu, _⟩ := ht hmem
      have hu : u ≤ β := abs_le_of_sq_add_sq_le (le_of_lt hβ) huw
      have hsA : 0 ≤ s t * A := mul_nonneg (path_rb.speed_nonneg t hmem) (le_of_lt hA)
      exact le_trans hdu (mul_le_mul_of_nonneg_left hu hsA)
  have h_int_const : ∫ t in r..b, s t * A * β = A * β * ∫ t in r..b, s t := by
    have : (fun t => s t * A * β) = fun t => (A * β) * s t := by ext t; ring
    rw [this, intervalIntegral.integral_const_mul]
  have hAb_nonneg : 0 ≤ A * β := mul_nonneg (le_of_lt hA) (le_of_lt hβ)
  have h_final : W b - W r ≤ 2 * β / Real.cos η * (A * R) := by
    calc W b - W r ≤ A * β * ∫ t in r..b, s t := by linarith
      _ ≤ A * β * (2 * R / Real.cos η) := mul_le_mul_of_nonneg_left h_int_s_le hAb_nonneg
      _ = 2 * β / Real.cos η * (A * R) := by ring
  linarith

/-- Step 3 in the proof of Corollary 2.6, the algebra. -/
theorem rest_constant (hβ : 0 < β) (lower : 1 + 2 * β ≤ limitConstant β) :
    1 - β / (1 + 4 * β) ≤
      limitConstant β - 2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile zero_lt_one hβ
  have hend : endAngle 1 β = ψT := hG.endAngle_eq zero_lt_one hβ
  set K := limitConstant β with hK_eq_def
  have hK_def : K = 2 * β / Real.sin ψT := by
    rw [hK_eq_def]
    change massConstant 1 β = _
    rw [massConstant, hend]
  set η := (ψT - Real.pi / 2) / 2 with hη_def
  rw [hend]
  change 1 - β / (1 + 4 * β) ≤ K - 2 * β / Real.cos η
  have hη_pos : 0 < η := by rw [hη_def]; linarith [hG.half_pi_lt]
  have hη_lt : η < Real.pi / 4 := by rw [hη_def]; linarith [hG.lt_pi]
  have hcos_pos : 0 < Real.cos η := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hsin_ψT : Real.sin ψT = Real.cos (2 * η) := by
    have : ψT = 2 * η + Real.pi / 2 := by rw [hη_def]; ring
    rw [this, Real.sin_add_pi_div_two]
  set X := Real.sin ψT with hX_def
  have hX_pos : 0 < X :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hG.half_pi_lt]) hG.lt_pi
  have hK_pos : 0 < K := by linarith
  have hKX : K * X = 2 * β := by
    rw [hK_def]
    exact div_mul_cancel₀ (2 * β) (ne_of_gt hX_pos)
  have hX_le : X ≤ 2 * β / (1 + 2 * β) := by
    rw [le_div_iff₀ (by linarith)]
    calc X * (1 + 2 * β) ≤ X * K := mul_le_mul_of_nonneg_left lower (le_of_lt hX_pos)
      _ = 2 * β := by rw [mul_comm, hKX]
  have hX_lt_one : X < 1 := by
    calc X ≤ 2 * β / (1 + 2 * β) := hX_le
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcos_sq : Real.cos η ^ 2 = (1 + X) / 2 := by
    have h2 : Real.cos (2 * η) = 2 * Real.cos η ^ 2 - 1 := Real.cos_two_mul η
    rw [hX_def]
    linarith [hsin_ψT]
  have h_inv_cos : 1 / Real.cos η ≤ 1 + (1 - X) / (2 * (1 + X)) := by
    have h1X : 0 < 1 + X := by linarith
    have h_eq : 1 / Real.cos η = √(2 / (1 + X)) := by
      rw [one_div, ← Real.sqrt_sq (le_of_lt hcos_pos), hcos_sq, ← Real.sqrt_inv, inv_div]
    rw [h_eq]
    set z := 2 / (1 + X) with hz_def
    have hz_pos : 0 ≤ z := div_nonneg zero_le_two (le_of_lt h1X)
    have h_amgm : √z ≤ (1 + z) / 2 := by
      have : 0 ≤ (√z - 1) ^ 2 := sq_nonneg _
      have hsq : √z ^ 2 = z := Real.sq_sqrt hz_pos
      linarith
    have h_alg : (1 + z) / 2 = 1 + (1 - X) / (2 * (1 + X)) := by
      rw [hz_def]
      field_simp
      ring
    linarith
  have h_2b_cos : 2 * β / Real.cos η ≤ K * X * (1 + (1 - X) / (2 * (1 + X))) := by
    rw [← hKX, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_inv_cos (by linarith)
  have h_K_sub : K * (1 - X) * (1 - X / (2 * (1 + X))) ≤ K - 2 * β / Real.cos η := by
    have h1X_ne : 1 + X ≠ 0 := by linarith
    have h_id : K - K * X * (1 + (1 - X) / (2 * (1 + X))) =
        K * (1 - X) * (1 - X / (2 * (1 + X))) := by
      field_simp
      ring
    linarith
  have h_K1X : 1 ≤ K * (1 - X) := by
    have : K * (1 - X) = K - 2 * β := by linarith [hKX]
    linarith
  have h_frac_le : X / (2 * (1 + X)) ≤ β / (1 + 4 * β) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : X * (1 + 2 * β) ≤ 2 * β := by
      rwa [le_div_iff₀ (by linarith)] at hX_le
    nlinarith
  have h_factor_nonneg : 0 ≤ 1 - X / (2 * (1 + X)) := by
    have : β / (1 + 4 * β) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  calc 1 - β / (1 + 4 * β)
      ≤ 1 - X / (2 * (1 + X)) := by linarith
    _ = 1 * (1 - X / (2 * (1 + X))) := by ring
    _ ≤ (K * (1 - X)) * (1 - X / (2 * (1 + X))) :=
        mul_le_mul_of_nonneg_right h_K1X h_factor_nonneg
    _ ≤ K - 2 * β / Real.cos η := h_K_sub

/-- Corollary 2.6 for a path. -/
theorem IsPath.limit_of_small (hβ : 0 < β) (hA : 0 < A) (hR : 0 < R)
    (path : IsPath 1 β A x n W s a b)
    (positive : ∀ t ∈ Icc a b, 0 < W t) (moving : ∀ t ∈ Icc a b, 0 < s t)
    (region : ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, dist (x t) (x r) ≤ 2 * R)
    (lower : 1 + 2 * β ≤ limitConstant β)
    (small : W a ≤ 3 / 4 * (A * R) / (1 + β) ^ 2 ∨ β ≤ 1 ∧ W a ≤ A * R / 5) :
    W b ≤ limitConstant β * (A * R) := by
  by_contra h_not_le
  push_neg at h_not_le
  obtain ⟨r, hr_mem, hWr, h_turn⟩ :=
    path.exists_quarter hβ hA positive moving region h_not_le
  have h_rest := path.rest_le hβ hA region hr_mem h_turn
  have h_const := rest_constant hβ lower
  have hAR_pos : 0 < A * R := mul_pos hA hR
  have h_Wa_bound : (1 + β) ^ 2 * W a ≤ (1 - β / (1 + 4 * β)) * (A * R) := by
    rcases small with h1 | ⟨hb1, h2⟩
    · have h1' : (1 + β) ^ 2 * W a ≤ 3 / 4 * (A * R) := by
        have hsq_pos : 0 < (1 + β) ^ 2 := sq_pos_of_pos (by linarith)
        rw [mul_comm]
        exact (le_div_iff₀ hsq_pos).mp h1
      have h_34 : (3 : ℝ) / 4 ≤ 1 - β / (1 + 4 * β) := by
        rw [le_sub_comm, div_le_iff₀ (by linarith)]
        linarith
      calc (1 + β) ^ 2 * W a ≤ 3 / 4 * (A * R) := h1'
        _ ≤ (1 - β / (1 + 4 * β)) * (A * R) :=
          mul_le_mul_of_nonneg_right h_34 (le_of_lt hAR_pos)
    · have h_45 : (1 + β) ^ 2 * W a ≤ 4 / 5 * (A * R) := by
        have hsq : (1 + β) ^ 2 ≤ 4 := by nlinarith
        have hWa_nonneg : 0 ≤ W a := le_of_lt (positive a ⟨le_rfl, path.le⟩)
        calc (1 + β) ^ 2 * W a ≤ 4 * W a := mul_le_mul_of_nonneg_right hsq hWa_nonneg
          _ ≤ 4 * (A * R / 5) := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 4 / 5 * (A * R) := by ring
      have h_15 : (4 : ℝ) / 5 ≤ 1 - β / (1 + 4 * β) := by
        rw [le_sub_comm, div_le_iff₀ (by linarith)]
        linarith
      calc (1 + β) ^ 2 * W a ≤ 4 / 5 * (A * R) := h_45
        _ ≤ (1 - β / (1 + 4 * β)) * (A * R) :=
          mul_le_mul_of_nonneg_right h_15 (le_of_lt hAR_pos)
  have h_Wb_le : W b ≤ limitConstant β * (A * R) := by
    calc W b ≤ W r + 2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) * (A * R) := h_rest
      _ ≤ (1 + β) ^ 2 * W a + 2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) * (A * R) := by
          linarith
      _ ≤ (1 - β / (1 + 4 * β)) * (A * R) +
            2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) * (A * R) := by
          linarith
      _ ≤ (limitConstant β - 2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2)) * (A * R) +
            2 * β / Real.cos ((endAngle 1 β - Real.pi / 2) / 2) * (A * R) := by
          have := mul_le_mul_of_nonneg_right h_const (le_of_lt hAR_pos)
          linarith
      _ = limitConstant β * (A * R) := by ring
  linarith

end HillasLimit
