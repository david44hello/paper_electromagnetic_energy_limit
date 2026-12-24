-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.PathLimit
public import HillasLimit.Proofs.Planar

/-!
# The lower bound `1 + 2β ≤ K(β)`

Steps 2 to 5 in the proof of Proposition 2.5, in units with `q = c = B = R = 1` and with the plane written
as complex numbers. The electric field has the constant size `β` and points to `C = -1` everywhere. The
particle first flies half a circle without electric field, to `A = 1`, and then to `C`. The parameter of
the second part is `t = π/2 - χ`, where `χ` is the angle between the flight and the direction to `C`.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- The denominator `1 + 2β cos t`. -/
noncomputable def fieldDen (β t : ℝ) : ℝ := 1 + 2 * β * Real.cos t

/-- The angle at `C` between the directions to the particle and to `A`. -/
noncomputable def fieldAngle (β t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, 1 / fieldDen β u

/-- The distance from the particle to `C`. -/
noncomputable def fieldDist (β t : ℝ) : ℝ := 2 * (1 + 2 * β) * Real.cos t / fieldDen β t

theorem fieldDen_pos {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Icc 0 (Real.pi / 2)) : 1 ≤ fieldDen β t := by
  have : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  unfold fieldDen
  nlinarith [mul_nonneg hβ.le this]

theorem fieldDen_continuous (β : ℝ) : Continuous (fieldDen β) := by
  unfold fieldDen
  fun_prop

private theorem inv_den_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun u => 1 / fieldDen β u) (Icc 0 (Real.pi / 2)) :=
  continuousOn_const.div (fieldDen_continuous β).continuousOn fun t ht =>
    (zero_lt_one.trans_le (fieldDen_pos hβ ht)).ne'

theorem fieldAngle_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fieldAngle β) (Icc 0 (Real.pi / 2)) := by
  have hπ := Real.pi_pos
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := Real.pi / 2)
    (f := fun u => 1 / fieldDen β u) (by
      rw [uIcc_of_le (by positivity)]
      exact (inv_den_continuousOn hβ).integrableOn_Icc)
  rwa [uIcc_of_le (by positivity)] at h

theorem fieldAngle_hasDerivAt {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fieldAngle β) (1 / fieldDen β t) t := by
  have h1 : Icc 0 (Real.pi / 2) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hc := inv_den_continuousOn hβ
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc.continuousAt h1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1.le]
    exact hc.mono (Icc_subset_Icc le_rfl ht.2.le)
  · exact hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
      (by rw [nhdsWithin_eq_nhds.2 h1])

theorem fieldDist_hasDerivAt {β t : ℝ} (hd : fieldDen β t ≠ 0) :
    HasDerivAt (fieldDist β) (-(2 * (1 + 2 * β) * Real.sin t / fieldDen β t ^ 2)) t := by
  have h1 : HasDerivAt (fun t => 2 * (1 + 2 * β) * Real.cos t) (2 * (1 + 2 * β) * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul _
  have h2 : HasDerivAt (fieldDen β) (2 * β * -Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul (2 * β)).const_add 1
  refine (h1.div h2 hd).congr_deriv ?_
  unfold fieldDen at hd ⊢
  field_simp
  ring

/-- The path stays in the ball: `r ≤ 2 cos ω`. -/
theorem fieldDist_le {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Icc 0 (Real.pi / 2)) :
    fieldDist β t ≤ 2 * Real.cos (fieldAngle β t) := by
  have hπ := Real.pi_pos
  set ρ : ℝ → ℝ := fun t => fieldDist β t / 2 with hρ
  have hden : ∀ t ∈ Icc 0 (Real.pi / 2), 0 < fieldDen β t := fun t h =>
    zero_lt_one.trans_le (fieldDen_pos hβ h)
  have hcosnn : ∀ t ∈ Icc 0 (Real.pi / 2), 0 ≤ Real.cos t := fun t h =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2⟩
  have hρeq (t : ℝ) : ρ t = (1 + 2 * β) * Real.cos t / fieldDen β t := by
    simp only [hρ, fieldDist]
    ring
  have hρc : ContinuousOn ρ (Icc 0 (Real.pi / 2)) := by
    intro t h
    exact ((fieldDist_hasDerivAt (hden t h).ne').continuousAt.div_const 2).continuousWithinAt
  -- `arccos ρ - ω` does not fall
  have hmono : MonotoneOn (fun t => Real.arccos (ρ t) - fieldAngle β t) (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((Real.continuous_arccos.comp_continuousOn hρc).sub (fieldAngle_continuousOn hβ)) ?_ ?_ <;>
      rw [interior_Icc]
    all_goals
      intro t h
      have hI := Ioo_subset_Icc_self h
      have hd := hden t hI
      have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])
      have hc0 := hcosnn t hI
      have hlt : (1 + 2 * β) * Real.cos t < fieldDen β t := by
        have : Real.cos t < 1 := by
          have := Real.sin_sq_add_cos_sq t
          nlinarith
        unfold fieldDen
        linarith
      have hρ1 : ρ t < 1 := by rw [hρeq, div_lt_one hd]; exact hlt
      have hρ0 : 0 ≤ ρ t := by rw [hρeq]; positivity
      have h1 : HasDerivAt ρ (-(2 * (1 + 2 * β) * Real.sin t / fieldDen β t ^ 2) / 2) t :=
        (fieldDist_hasDerivAt hd.ne').div_const 2
      have h2 := (Real.hasDerivAt_arccos (fun h => by linarith) hρ1.ne).comp t h1
      have h3 := h2.sub (fieldAngle_hasDerivAt hβ h)
    · exact h3.differentiableAt.differentiableWithinAt
    · rw [show deriv (fun t => Real.arccos (ρ t) - fieldAngle β t) t = _ from h3.deriv, sub_nonneg]
      -- `√(1 - ρ²) = √(D² - P² cos²) / D ≤ P sin / D`
      have h4 : √(1 - ρ t ^ 2) ≤ (1 + 2 * β) * Real.sin t / fieldDen β t := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [hρeq, div_pow, div_pow, le_div_iff₀ (by positivity), sub_mul, one_mul,
          div_mul_cancel₀ _ (by positivity)]
        have h5 := Real.sin_sq_add_cos_sq t
        have h6 : fieldDen β t ≤ 1 + 2 * β := by
          unfold fieldDen
          nlinarith [Real.cos_le_one t]
        have h7 : fieldDen β t ^ 2 ≤ (1 + 2 * β) ^ 2 := by gcongr
        have h8 : ((1 + 2 * β) * Real.sin t) ^ 2 + ((1 + 2 * β) * Real.cos t) ^ 2 = (1 + 2 * β) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, h5, mul_one]
        linarith
      have h9 : 0 < √(1 - ρ t ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      have h10 : 1 / fieldDen β t ≤
          1 / √(1 - ρ t ^ 2) * (2 * (1 + 2 * β) * Real.sin t / fieldDen β t ^ 2 / 2) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h9, one_div_mul_eq_div, div_le_iff₀ hd]
        refine h4.trans (le_of_eq ?_)
        field_simp
      refine h10.trans (le_of_eq ?_)
      ring
  have h0 : (0 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have h1 := hmono h0 ht ht.1
  have hzero : Real.arccos (ρ 0) - fieldAngle β 0 = 0 := by
    have : ρ 0 = 1 := by
      rw [hρeq, fieldDen, Real.cos_zero, mul_one, mul_one, div_self (by positivity)]
    rw [this, Real.arccos_one, fieldAngle, intervalIntegral.integral_same, sub_zero]
  simp only at h1
  rw [hzero, sub_nonneg] at h1
  have hω : 0 ≤ fieldAngle β t := intervalIntegral.integral_nonneg ht.1 fun u hu =>
    (one_div_pos.2 (hden u ⟨hu.1, hu.2.trans ht.2⟩)).le
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hω (Real.arccos_le_pi _) h1
  have hρ0 : 0 ≤ ρ t := by
    rw [hρeq]
    have := hcosnn t ht
    have := hden t ht
    positivity
  have hρ1 : ρ t ≤ 1 := by
    rw [hρeq, div_le_one (hden t ht), fieldDen]
    linarith [Real.cos_le_one t]
  rw [Real.cos_arccos (by linarith) hρ1] at h2
  simp only [hρ] at h2
  linarith

/-- The position. -/
noncomputable def fieldPos (β t : ℝ) : ℂ :=
  if t ≤ 0 then Complex.exp (Complex.I * t)
  else -1 + fieldDist β t * Complex.exp (Complex.I * fieldAngle β t)

/-- The direction of flight. -/
noncomputable def fieldDir (β t : ℝ) : ℂ :=
  if t ≤ 0 then Complex.I * Complex.exp (Complex.I * t)
  else Complex.I * Complex.exp (Complex.I * (t + fieldAngle β t : ℝ))

/-- The energy. -/
noncomputable def fieldEnergy (β t : ℝ) : ℝ := if t ≤ 0 then 1 else (1 + 2 * β) / fieldDen β t

/-- The length of path per `t`. -/
noncomputable def fieldSpeed (β t : ℝ) : ℝ := if t ≤ 0 then 1 else 2 * (1 + 2 * β) / fieldDen β t ^ 2

theorem norm_fieldPos_le {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Icc (-Real.pi) (Real.pi / 2)) :
    ‖fieldPos β t‖ ≤ 1 := by
  unfold fieldPos
  split_ifs with h
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · push Not at h
    have hI : t ∈ Icc 0 (Real.pi / 2) := ⟨h.le, ht.2⟩
    have h1 := fieldDist_le hβ hI
    have h2 : 0 ≤ fieldDist β t := by
      have := fieldDen_pos hβ hI
      have : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht.2⟩
      unfold fieldDist
      positivity
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have h3 := Real.sin_sq_add_cos_sq (fieldAngle β t)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-! ### The derivatives on the two parts -/

private theorem exp_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => Complex.exp (Complex.I * (f t : ℝ)))
      (Complex.exp (Complex.I * (f t : ℝ)) * (Complex.I * (f' : ℝ))) t :=
  (hf.ofReal_comp.const_mul Complex.I).cexp

private theorem left_eventually {t : ℝ} (ht : t < 0) : ∀ᶠ r in 𝓝 t, r ≤ 0 := by
  filter_upwards [Iio_mem_nhds ht] with r hr using le_of_lt hr

private theorem right_eventually {t : ℝ} (ht : 0 < t) : ∀ᶠ r in 𝓝 t, ¬r ≤ 0 := by
  filter_upwards [Ioi_mem_nhds ht] with r hr using not_le.2 hr

private theorem pos_left {β t : ℝ} (ht : t < 0) :
    HasDerivAt (fieldPos β) (fieldSpeed β t * fieldDir β t) t := by
  have h1 := exp_hasDerivAt (hasDerivAt_id t)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [left_eventually ht] with r hr
    simp only [fieldPos, if_pos hr, id]
  · simp only [fieldSpeed, fieldDir, if_pos ht.le, id]
    push_cast
    ring

private theorem dir_left {β t : ℝ} (ht : t < 0) :
    HasDerivAt (fieldDir β) (Complex.I * fieldDir β t) t := by
  have h1 := (exp_hasDerivAt (hasDerivAt_id t)).const_mul Complex.I
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [left_eventually ht] with r hr
    simp only [fieldDir, if_pos hr, id]
  · simp only [fieldDir, if_pos ht.le, id]
    push_cast
    ring

private theorem energy_left {β t : ℝ} (ht : t < 0) : HasDerivAt (fieldEnergy β) 0 t := by
  refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [left_eventually ht] with r hr
  simp only [fieldEnergy, if_pos hr]

private theorem exp_split (t w : ℝ) : Complex.exp (Complex.I * (t + w : ℝ)) =
    (Real.cos t + Real.sin t * Complex.I) * Complex.exp (Complex.I * (w : ℝ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (t : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private theorem pos_right {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fieldPos β) (fieldSpeed β t * fieldDir β t) t := by
  have hd : 0 < fieldDen β t := zero_lt_one.trans_le (fieldDen_pos hβ (Ioo_subset_Icc_self ht))
  have h1 := ((fieldDist_hasDerivAt hd.ne').ofReal_comp.mul
    (exp_hasDerivAt (fieldAngle_hasDerivAt hβ ht))).const_add (-1 : ℂ)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [right_eventually ht.1] with r hr
    simp only [fieldPos, if_neg hr, Pi.mul_apply]
  · have hdc : (fieldDen β t : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [fieldSpeed, fieldDir, if_neg (not_le.2 ht.1), exp_split, fieldDist]
    push_cast
    generalize Complex.exp (Complex.I * (fieldAngle β t : ℂ)) = e
    generalize (fieldDen β t : ℂ) = d at hdc ⊢
    have h2 : (2 * (1 + 2 * (β : ℂ)) / d ^ 2 * (Complex.I * ((Complex.cos t + Complex.sin t * Complex.I)
        * e))) = 2 * (1 + 2 * (β : ℂ)) / d ^ 2 * e * (Complex.I * Complex.cos t - Complex.sin t) := by
      linear_combination (2 * (1 + 2 * (β : ℂ)) / d ^ 2 * e * Complex.sin t) * Complex.I_sq
    rw [h2]
    field_simp
    ring

private theorem dir_right {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fieldDir β) ((1 + 1 / fieldDen β t : ℝ) * (Complex.I * fieldDir β t)) t := by
  have h1 := (exp_hasDerivAt ((hasDerivAt_id t).add (fieldAngle_hasDerivAt hβ ht))).const_mul Complex.I
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [right_eventually ht.1] with r hr
    simp only [fieldDir, if_neg hr, Pi.add_apply, id]
  · simp only [fieldDir, if_neg (not_le.2 ht.1), Pi.add_apply, id]
    push_cast
    ring

private theorem energy_right {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fieldEnergy β) ((1 + 2 * β) * (2 * β * Real.sin t) / fieldDen β t ^ 2) t := by
  have hd : 0 < fieldDen β t := zero_lt_one.trans_le (fieldDen_pos hβ (Ioo_subset_Icc_self ht))
  have h2 : HasDerivAt (fieldDen β) (2 * β * -Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul (2 * β)).const_add 1
  have h1 := (hasDerivAt_const t (1 + 2 * β)).div h2 hd.ne'
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [right_eventually ht.1] with r hr
    simp only [fieldEnergy, if_neg hr, Pi.div_apply]
  · ring

/-- Two continuous pieces that agree at `0`. -/
private theorem continuousOn_pieces {F : Type*} [TopologicalSpace F] {f g : ℝ → F} {b : ℝ}
    (hf : Continuous f) (hg : ContinuousOn g (Icc 0 b)) (h : f 0 = g 0) (a : ℝ) :
    ContinuousOn (fun t => if t ≤ 0 then f t else g t) (Icc a b) := by
  refine ContinuousOn.if ?_ ?_ ?_
  · intro t ht
    have : t = 0 := by
      have := frontier_le_subset_eq continuous_id continuous_const ht.2
      simpa using this
    rw [this, h]
  · exact hf.continuousOn
  · refine hg.mono fun t ht => ?_
    have h2 : t ∈ closure {t : ℝ | ¬t ≤ 0} := ht.2
    have h3 : closure {t : ℝ | ¬t ≤ 0} ⊆ Ici 0 := by
      refine closure_minimal (fun r hr => ?_) isClosed_Ici
      exact le_of_lt (not_le.1 hr)
    exact ⟨h3 h2, ht.1.2⟩

/-- A continuous curve with a bounded measurable derivative off the point `0` is absolutely
continuous. -/
private theorem ac_of_pieces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f f₁ f₂ : ℝ → F} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hf : ContinuousOn f (Icc a b))
    (h₁ : ContinuousOn f₁ (Icc a 0)) (h₂ : ContinuousOn f₂ (Icc 0 b))
    (d₁ : ∀ t ∈ Ioo a 0, HasDerivAt f (f₁ t) t) (d₂ : ∀ t ∈ Ioo 0 b, HasDerivAt f (f₂ t) t) :
    AbsolutelyContinuousOnInterval f a b := by
  have hab := ha.trans hb
  refine absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := {0})
    (f' := fun t => if t ≤ 0 then f₁ t else f₂ t) (by rwa [uIcc_of_le hab]) (countable_singleton 0)
    ?_ ?_
  · rintro t ⟨ht, h0⟩
    rw [min_eq_left hab, max_eq_right hab] at ht
    rcases lt_or_gt_of_ne h0 with h | h
    · simp only [if_pos h.le]
      exact d₁ t ⟨ht.1, h⟩
    · simp only [if_neg (not_le.2 h)]
      exact d₂ t ⟨h, ht.2⟩
  · have i₁ : IntervalIntegrable f₁ volume a 0 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ha])
    have i₂ : IntervalIntegrable f₂ volume 0 b :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hb])
    refine IntervalIntegrable.trans (b := 0) (i₁.congr fun t ht => ?_) (i₂.congr fun t ht => ?_)
    · rw [uIoc_of_le ha] at ht
      simp only [if_pos ht.2]
    · rw [uIoc_of_le hb] at ht
      simp only [if_neg (not_le.2 ht.1)]

private theorem fieldDist_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fieldDist β) (Icc 0 (Real.pi / 2)) := fun t h =>
  (fieldDist_hasDerivAt (zero_lt_one.trans_le
    (fieldDen_pos hβ h)).ne').continuousAt.continuousWithinAt

private theorem fieldAngle_zero (β : ℝ) : fieldAngle β 0 = 0 := intervalIntegral.integral_same

private theorem fieldDen_zero (β : ℝ) : fieldDen β 0 = 1 + 2 * β := by
  rw [fieldDen, Real.cos_zero, mul_one]

private theorem fieldPos_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fieldPos β) (Icc (-Real.pi) (Real.pi / 2)) := by
  refine continuousOn_pieces (f := fun t => Complex.exp (Complex.I * t))
    (g := fun t => -1 + fieldDist β t * Complex.exp (Complex.I * fieldAngle β t)) (by fun_prop) ?_ ?_ _
  · refine continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      (fieldDist_continuousOn hβ)).mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (fieldAngle_continuousOn hβ)))))
  · have : fieldDist β 0 = 2 := by
      rw [fieldDist, fieldDen_zero, Real.cos_zero, mul_one, mul_div_cancel_right₀ _ (by positivity)]
    rw [fieldAngle_zero, this]
    norm_num

private theorem fieldDir_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fieldDir β) (Icc (-Real.pi) (Real.pi / 2)) := by
  refine continuousOn_pieces (f := fun t => Complex.I * Complex.exp (Complex.I * t))
    (g := fun t => Complex.I * Complex.exp (Complex.I * (t + fieldAngle β t : ℝ))) (by fun_prop) ?_ ?_ _
  · exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.add (fieldAngle_continuousOn hβ)))))
  · rw [fieldAngle_zero, add_zero]

private theorem fieldEnergy_continuousOn {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fieldEnergy β) (Icc (-Real.pi) (Real.pi / 2)) := by
  refine continuousOn_pieces (f := fun _ => (1 : ℝ)) (g := fun t => (1 + 2 * β) / fieldDen β t)
    continuous_const ?_ ?_ _
  · exact continuousOn_const.div (fieldDen_continuous β).continuousOn fun t ht =>
      (zero_lt_one.trans_le (fieldDen_pos hβ ht)).ne'
  · rw [fieldDen_zero, div_self (by positivity)]

private theorem norm_fieldDir (β t : ℝ) : ‖fieldDir β t‖ = 1 := by
  unfold fieldDir
  split_ifs <;> rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The path in space. -/
theorem isPath_field {β : ℝ} (hβ : 0 < β) {e₁ e₂ : Space} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) :
    IsPath 1 β 1 (fun t => embed e₁ e₂ (fieldPos β t)) (fun t => embed e₁ e₂ (fieldDir β t))
      (fieldEnergy β) (fieldSpeed β) (-Real.pi) (Real.pi / 2) := by
  have hπ := Real.pi_pos
  have hb : 0 ≤ Real.pi / 2 := by positivity
  have ha : -Real.pi ≤ 0 := by linarith
  have hden : ∀ t ∈ Icc 0 (Real.pi / 2), 0 < fieldDen β t := fun t h =>
    zero_lt_one.trans_le (fieldDen_pos hβ h)
  have hDc : ContinuousOn (fieldDen β) (Icc 0 (Real.pi / 2)) := (fieldDen_continuous β).continuousOn
  have cont_left : ContinuousOn (fun t : ℝ => Complex.I * Complex.exp (Complex.I * t))
      (Icc (-Real.pi) 0) := by fun_prop
  have cont_right : ContinuousOn
      (fun t => Complex.I * Complex.exp (Complex.I * (t + fieldAngle β t : ℝ)))
      (Icc 0 (Real.pi / 2)) :=
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.add (fieldAngle_continuousOn hβ)))))
  have hna : ∀ᵐ t : ℝ, t ≠ -Real.pi := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ t : ℝ, t ≠ Real.pi / 2 := by simp [ae_iff, measure_singleton]
  have hn0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have L := embed_lipschitz h1 h2 h12
  refine
    { le := by linarith
      unit := fun t _ => by rw [norm_embed h1 h2 h12, norm_fieldDir]
      energy_nonneg := fun t ht => ?_
      speed_nonneg := fun t _ => ?_
      position_ac := L.comp_absolutelyContinuousOnInterval ?_
      direction_ac := L.comp_absolutelyContinuousOnInterval ?_
      energy_ac := ?_
      position_deriv := ?_
      key := ?_ }
  · unfold fieldEnergy
    split_ifs with h
    · exact zero_le_one
    · have := hden t ⟨(not_le.1 h).le, ht.2⟩
      positivity
  · unfold fieldSpeed
    split_ifs
    · exact zero_le_one
    · positivity
  · refine ac_of_pieces ha hb (fieldPos_continuousOn hβ)
      (f₁ := fun t => Complex.I * Complex.exp (Complex.I * t))
      (f₂ := fun t => ((2 * (1 + 2 * β) / fieldDen β t ^ 2 : ℝ) : ℂ) *
        (Complex.I * Complex.exp (Complex.I * (t + fieldAngle β t : ℝ)))) cont_left ?_ ?_ ?_
    · refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div (hDc.pow 2)
        fun t ht => ?_)).mul cont_right
      exact (pow_pos (hden t ht) 2).ne'
    · intro t ht
      refine (pos_left ht.2).congr_deriv ?_
      simp [fieldSpeed, fieldDir, ht.2.le]
    · intro t ht
      refine (pos_right hβ ht).congr_deriv ?_
      simp only [fieldSpeed, fieldDir, if_neg (not_le.2 ht.1)]
  · refine ac_of_pieces ha hb (fieldDir_continuousOn hβ)
      (f₁ := fun t => Complex.I * (Complex.I * Complex.exp (Complex.I * t)))
      (f₂ := fun t => ((1 + 1 / fieldDen β t : ℝ) : ℂ) *
        (Complex.I * (Complex.I * Complex.exp (Complex.I * (t + fieldAngle β t : ℝ)))))
      (continuousOn_const.mul cont_left) ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add
        (inv_den_continuousOn hβ))).mul (continuousOn_const.mul cont_right)
    · intro t ht
      refine (dir_left ht.2).congr_deriv ?_
      simp only [fieldDir, if_pos ht.2.le]
    · intro t ht
      refine (dir_right hβ ht).congr_deriv ?_
      simp only [fieldDir, if_neg (not_le.2 ht.1)]
  · refine ac_of_pieces ha hb (fieldEnergy_continuousOn hβ) (f₁ := fun _ => 0)
      (f₂ := fun t => (1 + 2 * β) * (2 * β * Real.sin t) / fieldDen β t ^ 2) continuousOn_const ?_
      (fun t ht => energy_left ht.2) (fun t ht => energy_right hβ ht)
    refine ContinuousOn.div (by fun_prop) (hDc.pow 2) fun t ht => ?_
    exact (pow_pos (hden t ht) 2).ne'
  · filter_upwards [hna, hnb, hn0] with t hta htb ht0 ht
    have h3 : HasDerivAt (fieldPos β) (fieldSpeed β t * fieldDir β t) t := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact pos_left h
      · exact pos_right hβ ⟨h, lt_of_le_of_ne ht.2 htb⟩
    have h4 := embed_hasDerivAt (e₁ := e₁) (e₂ := e₂) h3
    rwa [embed_real_mul] at h4
  · filter_upwards [hna, hnb, hn0] with t hta htb ht0 ht
    rcases lt_or_gt_of_ne ht0 with h | h
    · refine ⟨0, 0, by nlinarith [sq_nonneg β], ?_, ?_⟩
      · rw [(energy_left h).deriv, mul_zero]
      · rw [(embed_hasDerivAt (dir_left h)).deriv, norm_embed h1 h2 h12, norm_mul, Complex.norm_I,
          norm_fieldDir]
        simp [fieldEnergy, fieldSpeed, h.le]
    · have hI : t ∈ Ioo 0 (Real.pi / 2) := ⟨h, lt_of_le_of_ne ht.2 htb⟩
      have hd := hden t (Ioo_subset_Icc_self hI)
      refine ⟨β * Real.sin t, β * Real.cos t, le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩
      · rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
      · rw [(energy_right hβ hI).deriv]
        simp only [fieldSpeed, if_neg (not_le.2 h)]
        ring
      · rw [(embed_hasDerivAt (dir_right hβ hI)).deriv, norm_embed h1 h2 h12, norm_mul, norm_mul,
          Complex.norm_I, norm_fieldDir, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ 1 + 1 / fieldDen β t by positivity)]
        simp only [fieldEnergy, fieldSpeed, if_neg (not_le.2 h)]
        rw [show 1 + 1 / fieldDen β t = 2 * (β * Real.cos t + 1) / fieldDen β t by
          field_simp
          rw [fieldDen]
          ring]
        field_simp

theorem one_add_le_limitConstant {β : ℝ} (hβ : 0 < β) : 1 + 2 * β ≤ limitConstant β := by
  have hπ := Real.pi_pos
  have h1 : ‖(EuclideanSpace.single 0 1 : Space)‖ = 1 := by simp
  have h2 : ‖(EuclideanSpace.single 1 1 : Space)‖ = 1 := by simp
  have h12 : ⟪(EuclideanSpace.single 0 1 : Space), EuclideanSpace.single 1 1⟫ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have path := isPath_field hβ h1 h2 h12
  have region : ∀ t ∈ Icc (-Real.pi) (Real.pi / 2), ∀ r ∈ Icc (-Real.pi) (Real.pi / 2),
      dist (embed (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (fieldPos β t))
        (embed (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (fieldPos β r)) ≤ 2 * 1 := by
    intro t ht r hr
    rw [dist_eq_norm, ← embed_sub, norm_embed h1 h2 h12]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_fieldPos_le hβ ht, norm_fieldPos_le hβ hr]
  -- on the half circle alone the path turns by `π`
  have turning : endAngle 1 β ≤ ∫ t in (-Real.pi)..(Real.pi / 2),
      ‖deriv (fun t => embed (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (fieldDir β t)) t‖ := by
    obtain ⟨ψT, G, hG⟩ := exists_isProfile one_pos hβ
    rw [hG.endAngle_eq one_pos hβ]
    refine hG.lt_pi.le.trans ?_
    have h0 : (0 : ℝ) ∈ Icc (-Real.pi) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hl : -Real.pi ∈ Icc (-Real.pi) (Real.pi / 2) := ⟨le_rfl, by linarith⟩
    have hr : Real.pi / 2 ∈ Icc (-Real.pi) (Real.pi / 2) := ⟨by linarith, le_rfl⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (path.turning_integrable_sub hl h0)
      (path.turning_integrable_sub h0 hr)]
    have e1 : ∫ t in (-Real.pi)..0, ‖deriv (fun t => embed (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (fieldDir β t)) t‖ = ∫ _t in (-Real.pi)..0, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hn0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hn0] with t ht0 ht
      rw [uIoc_of_le (by linarith)] at ht
      rw [(embed_hasDerivAt (dir_left (lt_of_le_of_ne ht.2 ht0))).deriv, norm_embed h1 h2 h12, norm_mul,
        Complex.norm_I, norm_fieldDir, one_mul]
    have e2 : 0 ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), ‖deriv (fun t => embed (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (fieldDir β t)) t‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun t _ => norm_nonneg _
    rw [e1, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, zero_add]
    linarith
  have h := path.limit_of_turning (R := 1) one_pos hβ zero_le_one region turning
  have hE : fieldEnergy β (Real.pi / 2) = 1 + 2 * β := by
    rw [fieldEnergy, if_neg (by linarith), fieldDen, Real.cos_pi_div_two, mul_zero, add_zero, div_one]
  rw [hE, mul_one, mul_one] at h
  exact h

end HillasLimit
