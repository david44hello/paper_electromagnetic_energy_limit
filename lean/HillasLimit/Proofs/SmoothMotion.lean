-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.SmoothField

/-!
# The motion depends continuously on the field
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology ContDiff NNReal

private noncomputable def truncDenom (μ κ : ℝ) (z : ℂ) : ℝ :=
  max (√(‖z‖ ^ 2 + μ ^ 2)) κ

private noncomputable def truncVel (μ κ : ℝ) (z : ℂ) : ℂ :=
  z / truncDenom μ κ z

private lemma le_truncDenom (μ κ : ℝ) (z : ℂ) : κ ≤ truncDenom μ κ z :=
  le_max_right _ _

private lemma sqrt_le_truncDenom (μ κ : ℝ) (z : ℂ) : √(‖z‖ ^ 2 + μ ^ 2) ≤ truncDenom μ κ z :=
  le_max_left _ _

private lemma real_le_sqrt_sq_add_sq (μ a : ℝ) (ha : 0 ≤ a) : a ≤ √(a ^ 2 + μ ^ 2) := by
  calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ √(a ^ 2 + μ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg μ))

private lemma norm_le_sqrt_sq_add_sq (μ : ℝ) (z : ℂ) : ‖z‖ ≤ √(‖z‖ ^ 2 + μ ^ 2) :=
  real_le_sqrt_sq_add_sq μ ‖z‖ (norm_nonneg z)

private lemma norm_le_truncDenom (μ κ : ℝ) (z : ℂ) : ‖z‖ ≤ truncDenom μ κ z :=
  (norm_le_sqrt_sq_add_sq μ z).trans (sqrt_le_truncDenom μ κ z)

private lemma truncDenom_pos {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) (z : ℂ) : 0 < truncDenom μ κ z :=
  hκ.trans_le (le_truncDenom μ κ z)

private lemma norm_truncVel_le_one {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) (z : ℂ) :
    ‖truncVel μ κ z‖ ≤ 1 := by
  have hd : 0 < truncDenom μ κ z := truncDenom_pos hκ μ z
  rw [truncVel, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le]
  exact (div_le_one hd).2 (norm_le_truncDenom μ κ z)

private lemma truncVel_eq_unitVelocity {μ κ : ℝ} {z : ℂ} (hz : κ ≤ ‖z‖) :
    truncVel μ κ z = unitVelocity μ z := by
  unfold truncVel unitVelocity truncDenom
  have hle : κ ≤ √(‖z‖ ^ 2 + μ ^ 2) := hz.trans (norm_le_sqrt_sq_add_sq μ z)
  rw [max_eq_left hle]

private lemma abs_sqrt_sq_add_sub_le (μ : ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)| ≤ |a - b| := by
  rcases eq_or_ne (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2)) 0 with h0 | h0
  · have h1 : √(a ^ 2 + μ ^ 2) = 0 := by
      linarith [Real.sqrt_nonneg (a ^ 2 + μ ^ 2), Real.sqrt_nonneg (b ^ 2 + μ ^ 2)]
    have h2 : √(b ^ 2 + μ ^ 2) = 0 := by linarith
    simp [h1, h2]
  · have hpos : 0 < √(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2) := by
      have hge : 0 ≤ √(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact lt_of_le_of_ne hge (Ne.symm h0)
    have hsq : (√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)) * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2)) =
        (a - b) * (a + b) := by
      calc (√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)) * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2))
          = (√(a ^ 2 + μ ^ 2)) ^ 2 - (√(b ^ 2 + μ ^ 2)) ^ 2 := by ring
        _ = (a ^ 2 + μ ^ 2) - (b ^ 2 + μ ^ 2) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        _ = (a - b) * (a + b) := by ring
    have hab : a + b ≤ √(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2) :=
      add_le_add (real_le_sqrt_sq_add_sq μ a ha) (real_le_sqrt_sq_add_sq μ b hb)
    have hmul : |√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)| * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2)) ≤
        |a - b| * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2)) := by
      calc |√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)| * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2))
          = |(√(a ^ 2 + μ ^ 2) - √(b ^ 2 + μ ^ 2)) * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2))| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |(a - b) * (a + b)| := by rw [hsq]
        _ = |a - b| * (a + b) := by rw [abs_mul, abs_of_nonneg (add_nonneg ha hb)]
        _ ≤ |a - b| * (√(a ^ 2 + μ ^ 2) + √(b ^ 2 + μ ^ 2)) :=
            mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    exact le_of_mul_le_mul_right hmul hpos

private lemma abs_max_sub_max_le (x y c : ℝ) : |max x c - max y c| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · calc max x c - max y c ≤ max (y + |x - y|) c - max y c := by
          gcongr; linarith [le_abs_self (x - y)]
      _ ≤ max y c + |x - y| - max y c := by
          gcongr
          exact max_le (by linarith [le_max_left y c]) (by linarith [le_max_right y c, abs_nonneg (x - y)])
      _ = |x - y| := by ring
  · calc max y c - max x c ≤ max (x + |x - y|) c - max x c := by
          gcongr; linarith [neg_le_abs (x - y)]
      _ ≤ max x c + |x - y| - max x c := by
          gcongr
          exact max_le (by linarith [le_max_left x c]) (by linarith [le_max_right x c, abs_nonneg (x - y)])
      _ = |x - y| := by ring

private lemma abs_truncDenom_sub_le (μ κ : ℝ) (z w : ℂ) :
    |truncDenom μ κ z - truncDenom μ κ w| ≤ ‖z - w‖ := by
  calc |truncDenom μ κ z - truncDenom μ κ w|
      ≤ |√(‖z‖ ^ 2 + μ ^ 2) - √(‖w‖ ^ 2 + μ ^ 2)| := abs_max_sub_max_le _ _ _
    _ ≤ |‖z‖ - ‖w‖| := abs_sqrt_sq_add_sub_le μ ‖z‖ ‖w‖ (norm_nonneg z) (norm_nonneg w)
    _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w

private lemma norm_truncVel_sub_le {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) (z w : ℂ) :
    ‖truncVel μ κ z - truncVel μ κ w‖ ≤ (2 / κ) * ‖z - w‖ := by
  have hdz : 0 < truncDenom μ κ z := truncDenom_pos hκ μ z
  have hdw : 0 < truncDenom μ κ w := truncDenom_pos hκ μ w
  have hdz_ne : (truncDenom μ κ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdz.ne'
  have hdw_ne : (truncDenom μ κ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdw.ne'
  have hid : truncVel μ κ z - truncVel μ κ w =
      (z - w) / truncDenom μ κ z +
      w * ((truncDenom μ κ w - truncDenom μ κ z : ℝ) : ℂ) /
        ((truncDenom μ κ z * truncDenom μ κ w : ℝ) : ℂ) := by
    unfold truncVel
    push_cast
    field_simp [hdz_ne, hdw_ne]
    ring
  rw [hid]
  have h1 : ‖(z - w) / truncDenom μ κ z‖ ≤ ‖z - w‖ / κ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdz.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hκ (le_truncDenom μ κ z)
  have h2 : ‖w * ((truncDenom μ κ w - truncDenom μ κ z : ℝ) : ℂ) /
      ((truncDenom μ κ z * truncDenom μ κ w : ℝ) : ℂ)‖ ≤ ‖z - w‖ / κ := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hdz.le hdw.le)]
    have hnum : ‖w‖ * |truncDenom μ κ w - truncDenom μ κ z| ≤ truncDenom μ κ w * ‖z - w‖ := by
      rw [abs_sub_comm]
      exact mul_le_mul (norm_le_truncDenom μ κ w) (abs_truncDenom_sub_le μ κ z w)
        (abs_nonneg _) (hdw.le)
    calc ‖w‖ * |truncDenom μ κ w - truncDenom μ κ z| / (truncDenom μ κ z * truncDenom μ κ w)
        ≤ (truncDenom μ κ w * ‖z - w‖) / (truncDenom μ κ z * truncDenom μ κ w) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg hdz.le hdw.le)
      _ = ‖z - w‖ / truncDenom μ κ z := by
          rw [mul_comm (truncDenom μ κ z), mul_div_mul_left _ _ hdw.ne']
      _ ≤ ‖z - w‖ / κ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hκ (le_truncDenom μ κ z)
  calc ‖(z - w) / ↑(truncDenom μ κ z) +
        w * ↑(truncDenom μ κ w - truncDenom μ κ z) / ↑(truncDenom μ κ z * truncDenom μ κ w)‖
      ≤ ‖(z - w) / ↑(truncDenom μ κ z)‖ +
        ‖w * ↑(truncDenom μ κ w - truncDenom μ κ z) / ↑(truncDenom μ κ z * truncDenom μ κ w)‖ :=
          norm_add_le _ _
    _ ≤ ‖z - w‖ / κ + ‖z - w‖ / κ := add_le_add h1 h2
    _ = (2 / κ) * ‖z - w‖ := by ring

private lemma lipschitzWith_truncVel {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) :
    LipschitzWith (Real.toNNReal (2 / κ)) (truncVel μ κ) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  exact norm_truncVel_sub_le hκ μ z w

private lemma exists_pos_lower_bound_momentum {μ β T : ℝ} {X P ε : ℝ → ℂ}
    (h : IsPlaneMotion μ β X P ε T) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Icc 0 T, 2 * κ ≤ ‖P t‖ := by
  have hne : (Icc 0 T).Nonempty := nonempty_Icc.2 h.nonneg
  have hcomp : IsCompact (Icc 0 T) := isCompact_Icc
  have hcont : ContinuousOn (fun t => ‖P t‖) (Icc 0 T) := by
    have hc := h.momentum_ac.continuousOn
    rw [uIcc_of_le h.nonneg] at hc
    exact continuous_norm.comp_continuousOn hc
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hpos : 0 < ‖P t₀‖ := norm_pos_iff.2 (h.momentum_ne t₀ ht₀)
  refine ⟨‖P t₀‖ / 2, by linarith, fun t ht => ?_⟩
  have hle : ‖P t₀‖ ≤ ‖P t‖ := isMinOn_iff.1 hmin t ht
  linarith

private lemma planeMotion_field_intervalIntegrable {μ β T : ℝ} {X P ε : ℝ → ℂ}
    (h : IsPlaneMotion μ β X P ε T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable ε volume 0 t := by
  have hXac : AbsolutelyContinuousOnInterval X 0 t := ac_mono h.position_ac le_rfl ht.1 ht.2
  have hPac : AbsolutelyContinuousOnInterval P 0 t := ac_mono h.momentum_ac le_rfl ht.1 ht.2
  have hXd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt X (unitVelocity μ (P s)) s := by
    filter_upwards [h.position_deriv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  have hPd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt P (ε s + Complex.I * unitVelocity μ (P s)) s := by
    filter_upwards [h.momentum_deriv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  have hIntV : IntervalIntegrable (fun s => unitVelocity μ (P s)) volume 0 t :=
    intervalIntegrable_of_ae_hasDerivAt hXac hXd
  have hIntPV : IntervalIntegrable (fun s => ε s + Complex.I * unitVelocity μ (P s)) volume 0 t :=
    intervalIntegrable_of_ae_hasDerivAt hPac hPd
  have hIntIV : IntervalIntegrable (fun s => Complex.I * unitVelocity μ (P s)) volume 0 t :=
    hIntV.const_mul Complex.I
  have := hIntPV.sub hIntIV
  simpa only [add_sub_cancel_right] using this

private lemma planeMotion_momentum_eq {μ β T : ℝ} {X P ε : ℝ → ℂ}
    (h : IsPlaneMotion μ β X P ε T) :
    ∀ t ∈ Icc 0 T, P t = P 0 + (∫ s in (0 : ℝ)..t, ε s) + Complex.I * (X t - X 0) := by
  intro t ht
  have hXac : AbsolutelyContinuousOnInterval X 0 t := ac_mono h.position_ac le_rfl ht.1 ht.2
  have hPac : AbsolutelyContinuousOnInterval P 0 t := ac_mono h.momentum_ac le_rfl ht.1 ht.2
  have hXd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt X (unitVelocity μ (P s)) s := by
    filter_upwards [h.position_deriv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  have hPd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt P (ε s + Complex.I * unitVelocity μ (P s)) s := by
    filter_upwards [h.momentum_deriv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  have hintX : ∫ s in (0 : ℝ)..t, unitVelocity μ (P s) = X t - X 0 :=
    integral_eq_sub_of_ae_hasDerivAt hXac hXd
  have hintP : ∫ s in (0 : ℝ)..t, (ε s + Complex.I * unitVelocity μ (P s)) = P t - P 0 :=
    integral_eq_sub_of_ae_hasDerivAt hPac hPd
  have hIntV : IntervalIntegrable (fun s => unitVelocity μ (P s)) volume 0 t :=
    intervalIntegrable_of_ae_hasDerivAt hXac hXd
  have hIntIV : IntervalIntegrable (fun s => Complex.I * unitVelocity μ (P s)) volume 0 t :=
    hIntV.const_mul Complex.I
  have hIntE : IntervalIntegrable ε volume 0 t := planeMotion_field_intervalIntegrable h ht
  have hsplit : ∫ s in (0 : ℝ)..t, (ε s + Complex.I * unitVelocity μ (P s)) =
      (∫ s in (0 : ℝ)..t, ε s) + Complex.I * ∫ s in (0 : ℝ)..t, unitVelocity μ (P s) := by
    rw [intervalIntegral.integral_add hIntE hIntIV, intervalIntegral.integral_const_mul]
  rw [hsplit, hintX] at hintP
  calc P t = P 0 + (P t - P 0) := by ring
    _ = P 0 + ((∫ s in (0 : ℝ)..t, ε s) + Complex.I * (X t - X 0)) := by rw [← hintP]
    _ = P 0 + (∫ s in (0 : ℝ)..t, ε s) + Complex.I * (X t - X 0) := by ring

private lemma planeMotion_position_eq {μ β T : ℝ} {X P ε : ℝ → ℂ}
    (h : IsPlaneMotion μ β X P ε T) :
    ∀ t ∈ Icc 0 T, X t - X 0 = ∫ s in (0 : ℝ)..t, unitVelocity μ (P s) := by
  intro t ht
  have hXac : AbsolutelyContinuousOnInterval X 0 t := ac_mono h.position_ac le_rfl ht.1 ht.2
  have hXd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt X (unitVelocity μ (P s)) s := by
    filter_upwards [h.position_deriv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
  exact (integral_eq_sub_of_ae_hasDerivAt hXac hXd).symm

private lemma gronwall_integral_bound {T L η' : ℝ} {d : ℝ → ℝ}
    (hT : 0 ≤ T) (hL : 0 < L) (hη' : 0 ≤ η')
    (hd_cont : ContinuousOn d (Icc 0 T))
    (hd_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (hd_le : ∀ t ∈ Icc 0 T, d t ≤ ∫ s in (0 : ℝ)..t, L * (η' + d s)) :
    ∀ t ∈ Icc 0 T, d t ≤ η' * (Real.exp (L * t) - 1) := by
  have hg_cont : ContinuousOn (fun s => L * (η' + d s)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add hd_cont)
  have hg_int : IntervalIntegrable (fun s => L * (η' + d s)) volume 0 T :=
    hg_cont.intervalIntegrable_of_Icc hT
  let u : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, L * (η' + d s)
  have hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (L * (η' + d t)) t := by
    intro t ht
    have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcontAt : ContinuousAt (fun s => L * (η' + d s)) t := hg_cont.continuousAt hmem
    have hmeas : StronglyMeasurableAtFilter (fun s => L * (η' + d s)) (𝓝 t) volume :=
      (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hint_t : IntervalIntegrable (fun s => L * (η' + d s)) volume 0 t :=
      hg_cont.mono (Icc_subset_Icc_right ht.2.le) |>.intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcontAt
  let φ : ℝ → ℝ := fun t => η' - (u t + η') * Real.exp (-L * t)
  have hu_ac : AbsolutelyContinuousOnInterval u 0 T :=
    absolutelyContinuousOnInterval_integral hg_int left_mem_uIcc
  have hexp_cont : ContinuousOn (fun t => Real.exp (-L * t)) (uIcc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hexp_deriv : ∀ t, HasDerivAt (fun s => Real.exp (-L * s)) (-L * Real.exp (-L * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -L * s) (-L * 1) t := (hasDerivAt_id t).const_mul (-L)
    have h2 := h1.exp
    convert h2 using 1
    ring
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t => Real.exp (-L * t)) 0 T := by
    refine absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅) hexp_cont
      countable_empty (fun t _ => hexp_deriv t) ?_
    rw [uIcc_of_le hT] at hexp_cont
    exact (continuousOn_const.mul hexp_cont).intervalIntegrable_of_Icc hT
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => η') 0 T :=
    (LipschitzWith.const η').lipschitzOnWith.absolutelyContinuousOnInterval
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T :=
    hconst_ac.sub ((hu_ac.add hconst_ac).fun_mul hexp_ac)
  have hφ_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt φ (L * (u t - d t) * Real.exp (-L * t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun _ : ℝ => η') 0 t := hasDerivAt_const t η'
    have hd2 : HasDerivAt (fun s => (u s + η') * Real.exp (-L * s))
        (L * (η' + d t) * Real.exp (-L * t) + (u t + η') * (-L * Real.exp (-L * t))) t :=
      ((hu_deriv t ht).add_const η').mul (hexp_deriv t)
    have hd3 : HasDerivAt φ
        (0 - (L * (η' + d t) * Real.exp (-L * t) + (u t + η') * (-L * Real.exp (-L * t)))) t :=
      hd1.sub hd2
    convert hd3 using 1
    ring
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hd0 : d 0 ≤ 0 := by simpa using hd_le 0 ⟨le_rfl, hT⟩
    have h0 : d 0 = 0 := le_antisymm hd0 (hd_nonneg 0 ⟨le_rfl, hT⟩)
    simp [h0]
  · have hφ_ac_t : AbsolutelyContinuousOnInterval φ 0 t := ac_mono hφ_ac le_rfl ht.1 ht.2
    have hnonneg : ∀ᵐ s, s ∈ Icc 0 t → 0 ≤ deriv φ s := by
      have hae : ∀ᵐ s, s ∈ Icc 0 t → s ∈ Ioo 0 t := by
        have hnot : ∀ᵐ s : ℝ, s ≠ 0 ∧ s ≠ t :=
          (ae_iff.2 (by simp)).and (ae_iff.2 (by simp))
        filter_upwards [hnot] with s ⟨hs0, hst⟩ hmem
        exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs0), lt_of_le_of_ne hmem.2 hst⟩
      filter_upwards [hae] with s hs hmem
      have hsT : s ∈ Ioo 0 T := ⟨(hs hmem).1, (hs hmem).2.trans_le ht.2⟩
      rw [(hφ_deriv s hsT).deriv]
      have hdu : 0 ≤ u s - d s := sub_nonneg.2 (hd_le s ⟨hmem.1, hmem.2.trans ht.2⟩)
      exact mul_nonneg (mul_nonneg hL.le hdu) (Real.exp_pos _).le
    have hle0 : φ 0 ≤ φ t := le_of_ae_deriv_nonneg ht.1 hφ_ac_t hnonneg
    have hφ0 : φ 0 = 0 := by
      simp [φ, u]
    rw [hφ0] at hle0
    have h1 : (u t + η') * Real.exp (-L * t) ≤ η' := sub_nonneg.1 hle0
    have h2 : (u t + η') * Real.exp (-L * t) * Real.exp (L * t) ≤ η' * Real.exp (L * t) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : u t + η' ≤ η' * Real.exp (L * t) := by
      have hexp : Real.exp (-L * t) * Real.exp (L * t) = 1 := by
        rw [← Real.exp_add]
        simp
      rwa [mul_assoc, hexp, mul_one] at h2
    calc d t ≤ u t := hd_le t ht
      _ ≤ η' * Real.exp (L * t) - η' := by linarith
      _ = η' * (Real.exp (L * t) - 1) := by ring

/-- The motion depends continuously on the field: a smooth field gives nearly the same motion. -/
theorem IsPlaneMotion.exists_smooth {μ β T η : ℝ} {X P ε : ℝ → ℂ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (h : IsPlaneMotion μ β X P ε T) :
    ∃ X' P' ε' : ℝ → ℂ, IsPlaneMotion μ β X' P' ε' T ∧ ContDiff ℝ ∞ ε' ∧ X' 0 = X 0 ∧ P' 0 = P 0 ∧
      ∀ t ∈ Icc 0 T, ‖X' t - X t‖ ≤ η ∧ ‖P' t - P t‖ ≤ η := by
  have hT : 0 ≤ T := h.nonneg
  obtain ⟨κ, hκ, hP_lower⟩ := exists_pos_lower_bound_momentum h
  let η₀ : ℝ := min η κ
  have hη₀_pos : 0 < η₀ := lt_min hη hκ
  have hη₀_le_η : η₀ ≤ η := min_le_left _ _
  have hη₀_le_κ : η₀ ≤ κ := min_le_right _ _
  let L : ℝ := 2 / κ
  have hL_pos : 0 < L := div_pos zero_lt_two hκ
  let η' : ℝ := η₀ * Real.exp (-L * T)
  have hη'_pos : 0 < η' := mul_pos hη₀_pos (Real.exp_pos _)
  obtain ⟨ε', hε'_smooth, hε'_le, hε'_int⟩ :=
    exists_smooth_field hT hη'_pos h.field_measurable h.field_le
  let a' : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, ε' s
  have ha'_deriv : ∀ t, HasDerivAt a' (ε' t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right
      (hε'_smooth.continuous.intervalIntegrable 0 t)
      (hε'_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      (hε'_smooth.continuous.continuousAt)
  have ha'_cont : Continuous a' :=
    continuous_iff_continuousAt.2 fun t => (ha'_deriv t).continuousAt
  let F : ℝ → ℂ → ℂ := fun t z => truncVel μ κ (P 0 + a' t + Complex.I * (z - X 0))
  have hF_lip : ∀ t ∈ Icc 0 T, LipschitzWith (Real.toNNReal L) (F t) := by
    intro t _
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.coe_toNNReal _ hL_pos.le, dist_eq_norm, dist_eq_norm]
    calc ‖F t z₁ - F t z₂‖
        ≤ L * ‖(P 0 + a' t + Complex.I * (z₁ - X 0)) - (P 0 + a' t + Complex.I * (z₂ - X 0))‖ :=
          norm_truncVel_sub_le hκ μ _ _
      _ = L * ‖Complex.I * (z₁ - z₂)‖ := by
          congr 2; ring
      _ = L * ‖z₁ - z₂‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hF_cont : ∀ z, ContinuousOn (fun t => F t z) (Icc 0 T) := by
    intro z
    have hlip_cont : Continuous (truncVel μ κ) := (lipschitzWith_truncVel hκ μ).continuous
    exact (hlip_cont.comp (continuous_const.add ha'_cont |>.add continuous_const)).continuousOn
  have hF_bdd : ∀ t ∈ Icc 0 T, ∀ z, ‖F t z‖ ≤ (1 : ℝ≥0) := by
    intro t _ z
    exact norm_truncVel_le_one hκ μ _
  obtain ⟨X', hX'0, hX'_derivW⟩ :=
    exists_solution_of_bounded hT hF_lip hF_cont hF_bdd (X 0)
  let P' : ℝ → ℂ := fun t => P 0 + a' t + Complex.I * (X' t - X 0)
  have hP'0 : P' 0 = P 0 := by
    simp [P', a', hX'0]
  have hX'_cont : ContinuousOn X' (Icc 0 T) :=
    fun t ht => (hX'_derivW t ht).continuousWithinAt
  have hP'_cont : ContinuousOn P' (Icc 0 T) :=
    (continuousOn_const.add ha'_cont.continuousOn).add
      (continuousOn_const.mul (hX'_cont.sub continuousOn_const))
  have hX'_deriv_Ioo : ∀ t ∈ Ioo 0 T, HasDerivAt X' (truncVel μ κ (P' t)) t := by
    intro t ht
    exact (hX'_derivW t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hX'_ac : AbsolutelyContinuousOnInterval X' 0 T := by
    have hcont_u : ContinuousOn X' (uIcc 0 T) := by rwa [uIcc_of_le hT]
    have hF_comp_cont : ContinuousOn (fun t => truncVel μ κ (P' t)) (Icc 0 T) :=
      (lipschitzWith_truncVel hκ μ).continuous.comp_continuousOn hP'_cont
    refine absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      hcont_u countable_empty ?_ (hF_comp_cont.intervalIntegrable_of_Icc hT)
    intro t ht
    rw [min_eq_left hT, max_eq_right hT] at ht
    exact hX'_deriv_Ioo t ht.1
  have hP'_deriv_Ioo : ∀ t ∈ Ioo 0 T,
      HasDerivAt P' (ε' t + Complex.I * truncVel μ κ (P' t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => P 0 + a' s) (ε' t) t := (ha'_deriv t).const_add (P 0)
    have hd2 : HasDerivAt (fun s => Complex.I * (X' s - X 0))
        (Complex.I * truncVel μ κ (P' t)) t :=
      ((hX'_deriv_Ioo t ht).sub_const (X 0)).const_mul Complex.I
    exact hd1.add hd2
  have hP'_ac : AbsolutelyContinuousOnInterval P' 0 T := by
    have hcont_u : ContinuousOn P' (uIcc 0 T) := by rwa [uIcc_of_le hT]
    have hPd_cont : ContinuousOn (fun t => ε' t + Complex.I * truncVel μ κ (P' t)) (Icc 0 T) :=
      hε'_smooth.continuous.continuousOn.add
        (continuousOn_const.mul ((lipschitzWith_truncVel hκ μ).continuous.comp_continuousOn hP'_cont))
    refine absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      hcont_u countable_empty ?_ (hPd_cont.intervalIntegrable_of_Icc hT)
    intro t ht
    rw [min_eq_left hT, max_eq_right hT] at ht
    exact hP'_deriv_Ioo t ht.1
  have hX'_int : ∀ t ∈ Icc 0 T, X' t - X 0 = ∫ s in (0 : ℝ)..t, truncVel μ κ (P' s) := by
    intro t ht
    rw [← hX'0]
    have hX'ac_t : AbsolutelyContinuousOnInterval X' 0 t := ac_mono hX'_ac le_rfl ht.1 ht.2
    have hae : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt X' (truncVel μ κ (P' s)) s := by
      have hne : ∀ᵐ s : ℝ, s ≠ t := ae_iff.2 (by simp)
      filter_upwards [hne] with s hst hmem
      rw [uIoc_of_le ht.1] at hmem
      exact hX'_deriv_Ioo s ⟨hmem.1, (lt_of_le_of_ne hmem.2 hst).trans_le ht.2⟩
    exact (integral_eq_sub_of_ae_hasDerivAt hX'ac_t hae).symm
  let d : ℝ → ℝ := fun t => ‖X' t - X t‖
  have hd_cont : ContinuousOn d (Icc 0 T) := by
    have hX_cont : ContinuousOn X (Icc 0 T) := by
      have hc := h.position_ac.continuousOn
      rwa [uIcc_of_le hT] at hc
    exact continuous_norm.comp_continuousOn (hX'_cont.sub hX_cont)
  have hP_diff_le : ∀ t ∈ Icc 0 T, ‖P' t - P t‖ ≤ η' + d t := by
    intro t ht
    have hPt := planeMotion_momentum_eq h t ht
    have hIntE' : IntervalIntegrable ε' volume 0 t :=
      hε'_smooth.continuous.intervalIntegrable 0 t
    have hIntE : IntervalIntegrable ε volume 0 t :=
      planeMotion_field_intervalIntegrable h ht
    have hsub : P' t - P t =
        (∫ s in (0 : ℝ)..t, (ε' s - ε s)) + Complex.I * (X' t - X t) := by
      calc P' t - P t
          = (P 0 + (∫ s in (0 : ℝ)..t, ε' s) + Complex.I * (X' t - X 0)) -
            (P 0 + (∫ s in (0 : ℝ)..t, ε s) + Complex.I * (X t - X 0)) := by
              rw [← hPt]
        _ = ((∫ s in (0 : ℝ)..t, ε' s) - (∫ s in (0 : ℝ)..t, ε s)) + Complex.I * (X' t - X t) := by
              ring
        _ = (∫ s in (0 : ℝ)..t, (ε' s - ε s)) + Complex.I * (X' t - X t) := by
              rw [← intervalIntegral.integral_sub hIntE' hIntE]
    rw [hsub]
    have hint_le : ‖∫ s in (0 : ℝ)..t, (ε' s - ε s)‖ ≤ η' := by
      have hIntE'_T : IntervalIntegrable ε' volume 0 T :=
        hε'_smooth.continuous.intervalIntegrable 0 T
      have hIntE_T : IntervalIntegrable ε volume 0 T :=
        planeMotion_field_intervalIntegrable h ⟨hT, le_rfl⟩
      have hInt_norm_t : IntervalIntegrable (fun s => ‖ε s - ε' s‖) volume 0 t :=
        (hIntE.sub hIntE').norm
      have hInt_norm_tT : IntervalIntegrable (fun s => ‖ε s - ε' s‖) volume t T :=
        ((hIntE_T.sub hIntE'_T).norm).mono_set
          (uIcc_subset_uIcc (by rw [uIcc_of_le hT]; exact ht) (right_mem_uIcc))
      have hsplit_T : (∫ s in (0 : ℝ)..t, ‖ε s - ε' s‖) + (∫ s in t..T, ‖ε s - ε' s‖) =
          ∫ s in (0 : ℝ)..T, ‖ε s - ε' s‖ :=
        intervalIntegral.integral_add_adjacent_intervals hInt_norm_t hInt_norm_tT
      have hnonneg_tT : 0 ≤ ∫ s in t..T, ‖ε s - ε' s‖ :=
        intervalIntegral.integral_nonneg ht.2 (fun s _ => norm_nonneg _)
      calc ‖∫ s in (0 : ℝ)..t, (ε' s - ε s)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖ε' s - ε s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ = ∫ s in (0 : ℝ)..t, ‖ε s - ε' s‖ := by
            congr 1; ext s; exact norm_sub_rev _ _
        _ ≤ ∫ s in (0 : ℝ)..T, ‖ε s - ε' s‖ := by linarith
        _ ≤ η' := hε'_int
    calc ‖(∫ s in (0 : ℝ)..t, (ε' s - ε s)) + Complex.I * (X' t - X t)‖
        ≤ ‖∫ s in (0 : ℝ)..t, (ε' s - ε s)‖ + ‖Complex.I * (X' t - X t)‖ := norm_add_le _ _
      _ ≤ η' + d t := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add hint_le le_rfl
  have hd_le_int : ∀ t ∈ Icc 0 T, d t ≤ ∫ s in (0 : ℝ)..t, L * (η' + d s) := by
    intro t ht
    have hX'eq := hX'_int t ht
    have hXeq := planeMotion_position_eq h t ht
    have hdiff : X' t - X t =
        (∫ s in (0 : ℝ)..t, truncVel μ κ (P' s)) - (∫ s in (0 : ℝ)..t, unitVelocity μ (P s)) := by
      calc X' t - X t = (X' t - X 0) - (X t - X 0) := by ring
        _ = (∫ s in (0 : ℝ)..t, truncVel μ κ (P' s)) - (∫ s in (0 : ℝ)..t, unitVelocity μ (P s)) := by
            rw [hX'eq, hXeq]
    have hInt1 : IntervalIntegrable (fun s => truncVel μ κ (P' s)) volume 0 t := by
      refine ((lipschitzWith_truncVel hκ μ).continuous.comp_continuousOn
        (hP'_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hInt2 : IntervalIntegrable (fun s => unitVelocity μ (P s)) volume 0 t := by
      have hXac_t : AbsolutelyContinuousOnInterval X 0 t := ac_mono h.position_ac le_rfl ht.1 ht.2
      have hXd : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt X (unitVelocity μ (P s)) s := by
        filter_upwards [h.position_deriv] with s hs hst
        rw [uIoc_of_le ht.1] at hst
        exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
      exact intervalIntegrable_of_ae_hasDerivAt hXac_t hXd
    rw [← intervalIntegral.integral_sub hInt1 hInt2] at hdiff
    have hnorm_int : d t ≤ ∫ s in (0 : ℝ)..t, ‖truncVel μ κ (P' s) - unitVelocity μ (P s)‖ := by
      dsimp only [d]
      rw [hdiff]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    refine hnorm_int.trans ?_
    have hg_int : IntervalIntegrable (fun s => L * (η' + d s)) volume 0 t :=
      ((continuousOn_const.mul (continuousOn_const.add hd_cont)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    refine intervalIntegral.integral_mono_on ht.1 (hInt1.sub hInt2).norm hg_int ?_
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hPs_ge : κ ≤ ‖P s‖ := by linarith [hP_lower s hsT]
    rw [← truncVel_eq_unitVelocity hPs_ge]
    calc ‖truncVel μ κ (P' s) - truncVel μ κ (P s)‖
        ≤ L * ‖P' s - P s‖ := norm_truncVel_sub_le hκ μ _ _
      _ ≤ L * (η' + d s) := mul_le_mul_of_nonneg_left (hP_diff_le s hsT) hL_pos.le
  have hd_gronwall : ∀ t ∈ Icc 0 T, d t ≤ η' * (Real.exp (L * t) - 1) :=
    gronwall_integral_bound hT hL_pos hη'_pos.le hd_cont (fun t _ => norm_nonneg _) hd_le_int
  have hbounds : ∀ t ∈ Icc 0 T, d t ≤ η₀ ∧ ‖P' t - P t‖ ≤ η₀ := by
    intro t ht
    have hexp_le : Real.exp (L * t) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL_pos.le)
    have hprod_le : η' * Real.exp (L * t) ≤ η₀ := by
      calc η' * Real.exp (L * t)
          ≤ η₀ * Real.exp (-L * T) * Real.exp (L * T) :=
            mul_le_mul_of_nonneg_left hexp_le hη'_pos.le
        _ = η₀ * Real.exp (-L * T + L * T) := by rw [mul_assoc, ← Real.exp_add]
        _ = η₀ := by simp
    have hdt : d t ≤ η₀ - η' := by
      calc d t ≤ η' * (Real.exp (L * t) - 1) := hd_gronwall t ht
        _ = η' * Real.exp (L * t) - η' := by ring
        _ ≤ η₀ - η' := sub_le_sub_right hprod_le η'
    have hd_le_η₀ : d t ≤ η₀ := by linarith [hη'_pos]
    have hP_le_η₀ : ‖P' t - P t‖ ≤ η₀ := by
      calc ‖P' t - P t‖ ≤ η' + d t := hP_diff_le t ht
        _ ≤ η' + (η₀ - η') := add_le_add_right hdt η'
        _ = η₀ := by ring
    exact ⟨hd_le_η₀, hP_le_η₀⟩
  have hP'_ge_κ : ∀ t ∈ Icc 0 T, κ ≤ ‖P' t‖ := by
    intro t ht
    have h1 : 2 * κ ≤ ‖P t‖ := hP_lower t ht
    have h2 : ‖P' t - P t‖ ≤ κ := (hbounds t ht).2.trans hη₀_le_κ
    have h3 : ‖P t‖ - ‖P' t‖ ≤ ‖P' t - P t‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    linarith
  have hP'_ne : ∀ t ∈ Icc 0 T, P' t ≠ 0 := by
    intro t ht h0
    have := hP'_ge_κ t ht
    simp [h0] at this
    linarith
  have hae_Ioo : ∀ᵐ t, t ∈ Icc 0 T → t ∈ Ioo 0 T := by
    have hnot : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ T :=
      (ae_iff.2 (by simp)).and (ae_iff.2 (by simp))
    filter_upwards [hnot] with t ⟨ht0, htT⟩ hmem
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), lt_of_le_of_ne hmem.2 htT⟩
  have hX'_ae_deriv : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt X' (unitVelocity μ (P' t)) t := by
    filter_upwards [hae_Ioo] with t ht hmem
    rw [← truncVel_eq_unitVelocity (hP'_ge_κ t hmem)]
    exact hX'_deriv_Ioo t (ht hmem)
  have hP'_ae_deriv : ∀ᵐ t, t ∈ Icc 0 T →
      HasDerivAt P' (ε' t + Complex.I * unitVelocity μ (P' t)) t := by
    filter_upwards [hae_Ioo] with t ht hmem
    rw [← truncVel_eq_unitVelocity (hP'_ge_κ t hmem)]
    exact hP'_deriv_Ioo t (ht hmem)
  refine ⟨X', P', ε',
    { nonneg := hT
      position_ac := hX'_ac
      momentum_ac := hP'_ac
      momentum_ne := hP'_ne
      field_measurable := hε'_smooth.continuous.measurable
      field_le := hε'_le
      position_deriv := hX'_ae_deriv
      momentum_deriv := hP'_ae_deriv },
    hε'_smooth, hX'0, hP'0, fun t ht => ?_⟩
  exact ⟨(hbounds t ht).1.trans hη₀_le_η, (hbounds t ht).2.trans hη₀_le_η⟩

end HillasLimit
