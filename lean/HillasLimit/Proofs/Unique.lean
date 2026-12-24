-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Energy

/-!
# In uniform fields the start determines the motion
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- A momentum `p ≠ 0` has only one velocity. -/
theorem velocity_unique {c m : ℝ} {p v w : Space} (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v)
    (h' : IsVelocity c m p w) (hp : p ≠ 0) : v = w := by
  rcases hm.eq_or_lt with h0 | h0
  · rw [(h.2 h0.symm).2 hp, (h'.2 h0.symm).2 hp]
  · have h1 := (kineticEnergy_eq hc hm h).trans (kineticEnergy_eq hc hm h').symm
    unfold kineticEnergy at h1
    rw [ite_eq_right h0.ne', ite_eq_right h0.ne', mul_assoc, mul_assoc] at h1
    have h2 : lorentzFactor c v = lorentzFactor c w :=
      sub_left_injective (mul_right_cancel₀ (by positivity) h1)
    have h3 := (h.1 h0).2
    have h4 := (h'.1 h0).2
    rw [← h2] at h4
    have h5 : lorentzFactor c v * m ≠ 0 := fun h5 => hp (by rw [h3, h5, zero_smul])
    exact smul_right_injective Space h5 (h3.symm.trans h4)

/-- The function `p ↦ v` has a Lipschitz constant away from `p = 0`. -/
private theorem velocityOf_sub_le {c m k : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hk : 0 < k) {p r : Space}
    (hp : k ≤ ‖p‖) (hr : r ≠ 0) :
    ‖velocityOf c m r - velocityOf c m p‖ ≤ 2 * c / k * ‖r - p‖ := by
  have hr0 : 0 < ‖r‖ := norm_pos_iff.2 hr
  have hp0 : 0 < ‖p‖ := hk.trans_le hp
  unfold velocityOf
  set a := √(‖p‖ ^ 2 + (m * c) ^ 2) with ha
  set b := √(‖r‖ ^ 2 + (m * c) ^ 2) with hb
  have hpa : ‖p‖ ≤ a := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (m * c)])
  have hrb : ‖r‖ ≤ b := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (m * c)])
  have ha0 : 0 < a := hp0.trans_le hpa
  have hb0 : 0 < b := hr0.trans_le hrb
  have hab : |a - b| ≤ ‖r - p‖ := by
    have h1 := (energyOf_lipschitz one_pos (mul_nonneg hm hc.le)).dist_le_mul p r
    simpa [energyOf, Real.dist_eq, dist_eq_norm, norm_sub_rev p r] using h1
  have h2 : (c / b) • r - (c / a) • p = (c / a) • ((r - p) + ((a - b) / b) • r) := by
    have h3 : c / b = c / a + c / a * ((a - b) / b) := by
      field_simp
      ring
    rw [h3, smul_add, smul_sub, add_smul, smul_smul]
    abel
  have h4 : ‖((a - b) / b) • r‖ ≤ ‖r - p‖ := by
    rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hb0.le, div_mul_eq_mul_div,
      div_le_iff₀ hb0]
    exact mul_le_mul hab hrb (norm_nonneg _) (norm_nonneg _)
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc c / a * ‖(r - p) + ((a - b) / b) • r‖ ≤ c / k * (‖r - p‖ + ‖r - p‖) := by
        refine mul_le_mul (div_le_div_of_nonneg_left hc.le hk (hp.trans hpa))
          ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = 2 * c / k * ‖r - p‖ := by ring

/-- Two velocities differ by at most a multiple of the difference of the momenta, if one of the momenta
is not near `0`. -/
theorem velocity_sub_le {c m k : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hk : 0 < k) {p v r w : Space}
    (hv : IsVelocity c m p v) (hw : IsVelocity c m r w) (hp : k ≤ ‖p‖) :
    ‖w - v‖ ≤ 2 * c / k * ‖r - p‖ := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (hk.trans_le hp)
  by_cases hr : r = 0
  · have h1 := norm_velocity_le hc hm hv
    have h2 := norm_velocity_le hc hm hw
    have h3 : 2 * c / k * k ≤ 2 * c / k * ‖p‖ := mul_le_mul_of_nonneg_left hp (by positivity)
    rw [div_mul_cancel₀ _ hk.ne'] at h3
    rw [hr, zero_sub, norm_neg]
    linarith [norm_sub_le w v]
  · rw [velocity_unique hc hm hv (isVelocity_velocityOf hc hm hp0) hp0,
      velocity_unique hc hm hw (isVelocity_velocityOf hc hm hr) hr]
    exact velocityOf_sub_le hc hm hk hp hr

/-- A continuous function that is at most a multiple of its own integral from `0` vanishes. -/
theorem eq_zero_of_le_integral {T K : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (h : ∀ t ∈ Icc 0 T, f t ≤ K * ∫ r in 0..t, f r) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  set g := IccExtend hT ((Icc 0 T).domRestrict f) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.1 hf).Icc_extend'
  have hgf : ∀ t ∈ Icc 0 T, g t = f t := fun t ht => IccExtend_of_mem _ _ ht
  have hint : ∀ t ∈ Icc 0 T, ∫ r in 0..t, f r = ∫ r in 0..t, g r := fun t ht => by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    exact (hgf r ⟨hr.1, hr.2.trans ht.2⟩).symm
  have hd (t : ℝ) : HasDerivAt (fun s => ∫ r in 0..s, g r) (g t) t :=
    (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) (a := 0) (b := T)
    (f := fun s => ∫ r in 0..s, g r) (f' := g)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    intervalIntegral.integral_same (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have h1 : 0 ≤ ∫ r in 0..t, g r := by
        refine intervalIntegral.integral_nonneg ht.1 fun r hr => ?_
        have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht'.2⟩
        rw [hgf r hr']
        exact h0 r hr'
      rw [Real.norm_of_nonneg h1, hgf t ht', Real.norm_of_nonneg (h0 t ht'), ← hint t ht']
      exact h t ht')
  intro t ht
  refine le_antisymm ?_ (h0 t ht)
  have h1 := h t ht
  have h2 : ∫ r in 0..t, g r = 0 := key t ht
  rwa [hint t ht, h2, mul_zero] at h1

/-- The vector product with a constant second factor, times a number, as a linear map. -/
private noncomputable def crossMap (q : ℝ) (b : Space) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => q • cross u b
      map_add' := fun u w => by rw [cross_add_left, smul_add]
      map_smul' := fun k u => by rw [cross_smul_left, smul_comm, RingHom.id_apply] }

private theorem crossMap_apply (q : ℝ) (b u : Space) : crossMap q b u = q • cross u b := rfl

/-- In fields that are uniform in space, `E` depending on time and `B` constant, two motions without drag
with the same position and momentum at the start are the same, as long as the first one does not stop. -/
theorem motion_unique {q c m T : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hT : 0 ≤ T) {e : ℝ → Space} {b : Space}
    {x p v x' p' v' : ℝ → Space}
    (h : IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T)
    (h' : IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x' p' v' 0 T)
    (hx : x' 0 = x 0) (hp : p' 0 = p 0) (ne : ∀ t ∈ Icc 0 T, p t ≠ 0) :
    ∀ t ∈ Icc 0 T, x' t = x t ∧ p' t = p t := by
  -- the momentum of the first motion stays above a positive value
  obtain ⟨k, hk, hkp⟩ : ∃ k : ℝ, 0 < k ∧ ∀ t ∈ Icc 0 T, k ≤ ‖p t‖ := by
    have hcont : ContinuousOn (fun t => ‖p t‖) (Icc 0 T) := by
      have := h.momentum_ac.continuousOn
      rw [uIcc_of_le hT] at this
      exact this.norm
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hcont
    exact ⟨‖p r‖, norm_pos_iff.2 (ne r hr), fun t ht => hmin ht⟩
  have hxac : AbsolutelyContinuousOnInterval (fun t => x' t - x t) 0 T :=
    h'.position_ac.sub h.position_ac
  -- the difference of the momenta follows from the difference of the positions
  have hP : ∀ t ∈ Icc 0 T, p' t - p t = crossMap q b (x' t - x t) := by
    intro t ht
    have hac : AbsolutelyContinuousOnInterval
        (fun t => (p' t - p t) - crossMap q b (x' t - x t)) 0 T :=
      (h'.momentum_ac.sub h.momentum_ac).sub
        ((crossMap q b).lipschitzWith.comp_absolutelyContinuousOnInterval hxac)
    have h1 := integral_eq_sub_of_ae_hasDerivAt (V := fun _ => 0) (ac_mono hac le_rfl ht.1 ht.2) (by
      filter_upwards [h.position_deriv, h'.position_deriv, h.momentum_deriv, h'.momentum_deriv]
        with r h1 h2 h3 h4 hr
      rw [uIoc_of_le ht.1] at hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
      refine (((h4 hr').sub (h3 hr')).sub
        ((crossMap q b).hasFDerivAt.comp_hasDerivAt r ((h2 hr').sub (h1 hr')))).congr_deriv ?_
      rw [map_sub, crossMap_apply, crossMap_apply]
      module)
    rw [intervalIntegral.integral_zero, hx, hp, sub_self, sub_self, map_zero, sub_self, sub_zero] at h1
    exact sub_eq_zero.1 h1.symm
  -- the distance is at most a multiple of its own integral
  have hzero := eq_zero_of_le_integral (K := 2 * c / k * ‖crossMap q b‖) hT
    (f := fun t => ‖x' t - x t‖) (by
      have := hxac.continuousOn
      rw [uIcc_of_le hT] at this
      exact this.norm) (fun t _ => norm_nonneg _) (fun t ht => by
      have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl ht.2
      have h1 := integral_eq_sub_of_ae_hasDerivAt (V := fun r => v' r - v r)
        (ac_mono hxac le_rfl ht.1 ht.2) (by
          filter_upwards [h.position_deriv, h'.position_deriv] with r h1 h2 hr
          rw [uIoc_of_le ht.1] at hr
          have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
          exact (h2 hr').sub (h1 hr'))
      rw [hx, sub_self, sub_zero] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr => ?_)
        ((hxac.continuousOn.mono hsub).norm.intervalIntegrable.const_mul _)
      have hr' : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
      calc ‖v' r - v r‖ ≤ 2 * c / k * ‖p' r - p r‖ :=
            velocity_sub_le hc hm hk (h.velocity r hr') (h'.velocity r hr') (hkp r hr')
        _ ≤ 2 * c / k * (‖crossMap q b‖ * ‖x' r - x r‖) := by
            rw [hP r hr']
            exact mul_le_mul_of_nonneg_left ((crossMap q b).le_opNorm _) (by positivity)
        _ = 2 * c / k * ‖crossMap q b‖ * ‖x' r - x r‖ := by ring)
  intro t ht
  have h1 : x' t - x t = 0 := norm_eq_zero.1 (hzero t ht)
  refine ⟨sub_eq_zero.1 h1, sub_eq_zero.1 ?_⟩
  rw [hP t ht, h1, map_zero]

end HillasLimit
