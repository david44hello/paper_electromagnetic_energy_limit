-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Energy
public import HillasLimit.Proofs.Path

/-!
# The motion of a particle that does not stop is a path in the sense of `IsPath`
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {q c m B₀ E₀ t₀ t₁ θ : ℝ} {E B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}

/-- The energy is absolutely continuous. -/
theorem IsMotion.energy_ac (hc : 0 < c) (hm : 0 ≤ m) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) :
    AbsolutelyContinuousOnInterval (fun t => kineticEnergy c m (p t) (v t)) t₀ t₁ := by
  refine ((energyOf_lipschitz hc hm).comp_absolutelyContinuousOnInterval motion.momentum_ac).congr
    fun t h => ?_
  rw [uIcc_of_le ht] at h
  exact (kineticEnergy_eq hc hm (motion.velocity t h)).symm

/-- A part of a motion is a motion. -/
theorem IsMotion.mono (motion : IsMotion q c m E B lam x p v t₀ t₁) {r₀ r₁ : ℝ} (h0 : t₀ ≤ r₀)
    (h : r₀ ≤ r₁) (h1 : r₁ ≤ t₁) : IsMotion q c m E B lam x p v r₀ r₁ := by
  have hsub : Icc r₀ r₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc h0 h1
  exact
    { velocity := fun t ht => motion.velocity t (hsub ht)
      drag_nonneg := fun t ht => motion.drag_nonneg t (hsub ht)
      position_ac := ac_mono motion.position_ac h0 h h1
      momentum_ac := ac_mono motion.momentum_ac h0 h h1
      position_deriv := by filter_upwards [motion.position_deriv] with t ht h using ht (hsub h)
      momentum_deriv := by filter_upwards [motion.momentum_deriv] with t ht h using ht (hsub h) }

private theorem ae_ne (r : ℝ) : ∀ᵐ t : ℝ, t ≠ r := by simp [ae_iff, measure_singleton]

/-- At almost every time with `p ≠ 0` the power is `q E · v - lam |v|²`. -/
theorem IsMotion.energy_deriv (hc : 0 < c) (hm : 0 ≤ m)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) :
    ∀ᵐ t, t ∈ Icc t₀ t₁ → p t ≠ 0 → deriv (fun t => kineticEnergy c m (p t) (v t)) t =
      q * ⟪E (x t) t, v t⟫ - lam t * ‖v t‖ ^ 2 := by
  filter_upwards [motion.momentum_deriv, ae_ne t₀, ae_ne t₁] with t h h0 h1 ht hp
  have hI : t ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
  have h2 := energyOf_hasDerivAt hc hm (motion.velocity t ht) hp (h ht)
  have h3 : (fun t => kineticEnergy c m (p t) (v t)) =ᶠ[𝓝 t] fun t => energyOf c m (p t) := by
    filter_upwards [Ioo_mem_nhds hI.1 hI.2] with r hr
    exact kineticEnergy_eq hc hm (motion.velocity r (Ioo_subset_Icc_self hr))
  rw [(h2.congr_of_eventuallyEq h3).deriv, inner_sub_right, real_inner_smul_right, inner_add_right,
    inner_cross_self, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]

/-- Where the particle is at rest, its energy has the least value, so the derivative vanishes. -/
theorem IsMotion.energy_deriv_rest (hc : 0 < c) (hm : 0 ≤ m)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) :
    ∀ᵐ t, t ∈ Icc t₀ t₁ → p t = 0 → deriv (fun t => kineticEnergy c m (p t) (v t)) t = 0 := by
  filter_upwards [ae_ne t₀, ae_ne t₁] with t h0 h1 ht hp
  have hI : t ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards [Ioo_mem_nhds hI.1 hI.2] with r hr
  rw [kineticEnergy_eq hc hm (motion.velocity t ht), hp, energyOf_zero hc hm,
    kineticEnergy_eq hc hm (motion.velocity r (Ioo_subset_Icc_self hr))]
  exact energyOf_nonneg hc hm _

/-- The function `p ↦ p / |p|` has a Lipschitz constant away from `0`. -/
private theorem direction_lipschitz {k : ℝ} (hk : 0 < k) :
    LipschitzOnWith (Real.toNNReal (2 / k)) (fun z : Space => ‖z‖⁻¹ • z) {z | k ≤ ‖z‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have hz0 : 0 < ‖z‖ := hk.trans_le hz
  have hw0 : 0 < ‖w‖ := hk.trans_le hw
  have h1 : ‖z‖⁻¹ • z - ‖w‖⁻¹ • w = ‖z‖⁻¹ • ((z - w) + (1 - ‖z‖ * ‖w‖⁻¹) • w) := by
    have : ‖z‖⁻¹ * (‖z‖ * ‖w‖⁻¹) = ‖w‖⁻¹ := by field_simp
    rw [smul_add, smul_sub, sub_smul, smul_sub, one_smul, smul_smul, this]
    abel
  have h2 : ‖(1 - ‖z‖ * ‖w‖⁻¹) • w‖ ≤ ‖z - w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : |1 - ‖z‖ * ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖z‖| := by
      rw [← abs_of_pos hw0, ← abs_mul, abs_of_pos hw0]
      congr 1
      field_simp
    rw [h3, norm_sub_rev z w]
    exact abs_norm_sub_norm_le w z
  rw [h1, norm_smul, norm_inv, norm_norm]
  calc ‖z‖⁻¹ * ‖(z - w) + (1 - ‖z‖ * ‖w‖⁻¹) • w‖ ≤ k⁻¹ * (‖z - w‖ + ‖z - w‖) := by
        refine mul_le_mul (inv_anti₀ hk hz) ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
          (by positivity)
    _ = 2 / k * ‖z - w‖ := by ring

/-- Steps 1 and 2 in the proof of Theorem 2.2: along and across the path. -/
theorem IsMotion.isPath (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (hθ : 0 < θ) (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) (hp : ∀ t ∈ Icc t₀ t₁, p t ≠ 0)
    (hW : ∀ t ∈ Icc t₀ t₁, kineticEnergy c m (p t) (v t) ≤ θ * (‖p t‖ * ‖v t‖)) :
    IsPath θ (E₀ / (c * B₀)) (q * c * B₀) x (fun t => ‖p t‖⁻¹ • p t)
      (fun t => kineticEnergy c m (p t) (v t)) (fun t => ‖v t‖) t₀ t₁ := by
  have hpos : ∀ t ∈ Icc t₀ t₁, 0 < ‖p t‖ := fun t h => norm_pos_iff.2 (hp t h)
  -- the momentum stays above a positive value
  obtain ⟨k, hk, hkp⟩ : ∃ k : ℝ, 0 < k ∧ ∀ t ∈ Icc t₀ t₁, k ≤ ‖p t‖ := by
    have hcont : ContinuousOn (fun t => ‖p t‖) (Icc t₀ t₁) := by
      have := motion.momentum_ac.continuousOn
      rw [uIcc_of_le ht] at this
      exact this.norm
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) hcont
    exact ⟨‖p r‖, hpos r hr, fun t h => hmin h⟩
  have hnE (t : ℝ) (h : t ∈ Icc t₀ t₁) : 0 ≤ kineticEnergy c m (p t) (v t) := by
    rw [kineticEnergy_eq hc hm (motion.velocity t h)]
    exact energyOf_nonneg hc hm _
  refine
    { le := ht
      unit := fun t h => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos t h).ne']
      energy_nonneg := hnE
      speed_nonneg := fun t _ => norm_nonneg _
      position_ac := motion.position_ac
      direction_ac := (direction_lipschitz hk).comp_absolutelyContinuousOnInterval
        (fun t h => hkp t (by rwa [uIcc_of_le ht] at h)) motion.momentum_ac
      energy_ac := motion.energy_ac hc hm ht
      position_deriv := ?_
      key := ?_ }
  · filter_upwards [motion.position_deriv] with t h h'
    rw [← velocity_eq hc hm (motion.velocity t h') (hp t h')]
    exact h h'
  filter_upwards [motion.momentum_deriv, motion.energy_deriv hc hm, fields] with t h1 h2 h3 h
  have hP := hpos t h
  have hvel := motion.velocity t h
  have hvn := velocity_eq hc hm hvel (hp t h)
  obtain ⟨hEb, hBb⟩ := h3 h
  set n := ‖p t‖⁻¹ • p t with hn
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hP.ne']
  have hpn : p t = ‖p t‖ • n := by rw [hn, smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
  set F := E (x t) t with hF
  set b := B (x t) t with hb
  set a := ⟪n, F⟫ with ha
  -- the part of `E` across the direction of flight
  have hsplit : a ^ 2 + ‖F - a • n‖ ^ 2 = ‖F‖ ^ 2 := by
    have hFn : ⟪F, n⟫ = a := by rw [ha, real_inner_comm]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn1, Real.norm_eq_abs, mul_one, sq_abs, hFn]
    ring
  have hcB : 0 < c * B₀ := by positivity
  refine ⟨a / (c * B₀), ‖F - a • n‖ / (c * B₀), ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, div_pow, ← add_div, hsplit]
    gcongr
  · -- along the path
    rw [h2 h (hp t h)]
    have h4 : ⟪F, v t⟫ = ‖v t‖ * a := by
      conv_lhs => rw [hvn]
      rw [real_inner_smul_right, real_inner_comm]
    have h5 := mul_nonneg (motion.drag_nonneg t h) (sq_nonneg ‖v t‖)
    rw [h4]
    have h6 : ‖v t‖ * (q * c * B₀) * (a / (c * B₀)) = q * (‖v t‖ * a) := by field_simp
    rw [h6]
    linarith
  · -- across the path
    have hd := h1 h
    set P' := q • (F + cross (v t) b) - lam t • v t with hP'
    have hnorm : HasDerivAt (fun r => ‖p r‖) ⟪n, P'⟫ t := by
      have h4 : HasDerivAt (fun r => √(‖p r‖ ^ 2)) (2 * ⟪p t, P'⟫ / (2 * √(‖p t‖ ^ 2))) t :=
        hd.norm_sq.sqrt (by positivity)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h4
      refine h4.congr_deriv ?_
      rw [hn, real_inner_smul_left]
      field_simp
    have hdir : HasDerivAt (fun r => ‖p r‖⁻¹ • p r) (‖p t‖⁻¹ • (P' - ⟪n, P'⟫ • n)) t := by
      refine ((hnorm.inv hP.ne').smul hd).congr_deriv ?_
      have e : (-⟪n, P'⟫ / ‖p t‖ ^ 2) • p t = (-(‖p t‖⁻¹ * ⟪n, P'⟫)) • n := by
        conv_lhs => rw [show p t = ‖p t‖ • n from hpn, smul_smul]
        rw [norm_smul, hn1, norm_norm, mul_one]
        congr 1
        field_simp
      change ‖p t‖⁻¹ • P' + (-⟪n, P'⟫ / ‖p t‖ ^ 2) • p t = _
      rw [e]
      module
    rw [hdir.deriv]
    -- only the parts of the force across `n` remain
    have hncross : ⟪n, cross (v t) b⟫ = 0 := by
      rw [hvn, cross_smul_left, real_inner_smul_right, inner_cross_self, mul_zero]
    have hinner : ⟪n, P'⟫ = q * a - lam t * ‖v t‖ := by
      rw [hP', inner_sub_right, real_inner_smul_right, inner_add_right, hncross, add_zero,
        real_inner_smul_right]
      congr 2
      conv_lhs => rw [hvn]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn1]
      ring
    have hperp : P' - ⟪n, P'⟫ • n = q • ((F - a • n) + cross (v t) b) := by
      rw [hinner, hP']
      have : lam t • v t = (lam t * ‖v t‖) • n := by
        conv_lhs => rw [hvn]
        rw [smul_smul]
      rw [this]
      module
    rw [hperp, norm_smul, norm_inv, norm_norm, norm_smul, Real.norm_of_nonneg hq.le]
    have h7 : ‖(F - a • n) + cross (v t) b‖ ≤ ‖F - a • n‖ + c * B₀ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_cross_le _ _).trans ?_))
      exact mul_le_mul (norm_velocity_le hc hm hvel) hBb (norm_nonneg _) hc.le
    calc kineticEnergy c m (p t) (v t) * (‖p t‖⁻¹ * (q * ‖(F - a • n) + cross (v t) b‖)) ≤
          θ * (‖p t‖ * ‖v t‖) * (‖p t‖⁻¹ * (q * (‖F - a • n‖ + c * B₀))) := by
          refine mul_le_mul (hW t h) ?_ (by positivity) (by positivity)
          gcongr
      _ = θ * (‖v t‖ * (q * c * B₀) * (‖F - a • n‖ / (c * B₀) + 1)) := by
          field_simp

/-- The first part of Theorem 2.8, for a part of the motion. -/
theorem IsMotion.energy_growth (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (fields : ∀ᵐ t, t ∈ Icc t₀ t₁ → ‖E (x t) t‖ ≤ E₀) :
    kineticEnergy c m (p t₁) (v t₁) - kineticEnergy c m (p t₀) (v t₀) ≤ q * E₀ * c * (t₁ - t₀) := by
  have key := sub_le_integral_of_ae_deriv_le ht (motion.energy_ac hc hm ht)
    (g := fun _ => q * E₀ * c) intervalIntegrable_const (by
      filter_upwards [motion.energy_deriv hc hm, motion.energy_deriv_rest hc hm, fields] with t h1 h2 h3 h
      by_cases hp : p t = 0
      · rw [h2 h hp]
        positivity
      · rw [h1 h hp]
        have h4 := real_inner_le_norm (E (x t) t) (v t)
        have h5 : ‖E (x t) t‖ * ‖v t‖ ≤ E₀ * c :=
          mul_le_mul (h3 h) (norm_velocity_le hc hm (motion.velocity t h)) (norm_nonneg _) hE.le
        have h6 := mul_nonneg (motion.drag_nonneg t h) (sq_nonneg ‖v t‖)
        have h7 := mul_le_mul_of_nonneg_left (h4.trans h5) hq.le
        linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at key
  linarith

/-- At almost every zero of a function that has a derivative there, the derivative vanishes. -/
private theorem ae_deriv_eq_zero_of_zero (f : ℝ → Space) :
    ∀ᵐ t, ∀ f' : Space, HasDerivAt f f' t → f t = 0 → f' = 0 := by
  -- the zeros that are isolated on the right are countable
  have hcount : {t ∈ {t | f t = 0} | 𝓝[{t | f t = 0} ∩ Ioi t] t = ⊥}.Countable :=
    countable_setOf_isolated_right_within
  filter_upwards [hcount.ae_notMem volume] with t ht f' hd h0
  have hne : (𝓝[{t | f t = 0} ∩ Ioi t] t).NeBot := by
    rw [neBot_iff]
    exact fun h => ht ⟨h0, h⟩
  have h1 : Tendsto (_root_.slope f t) (𝓝[{t | f t = 0} ∩ Ioi t] t) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono t fun r hr => (ne_of_gt hr.2 : r ≠ t))
  have h2 : Tendsto (_root_.slope f t) (𝓝[{t | f t = 0} ∩ Ioi t] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : f r = 0 := hr.1
    rw [slope_def_module, h0, hr0, sub_zero, smul_zero]
  exact tendsto_nhds_unique h1 h2

/-- The energy grows by at most the work of the electric field. -/
theorem IsMotion.energy_le_work (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (ht : t₀ ≤ t₁)
    (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (h : IntervalIntegrable (fun t => ⟪E (x t) t, v t⟫) volume t₀ t₁) :
    kineticEnergy c m (p t₁) (v t₁) - kineticEnergy c m (p t₀) (v t₀) ≤
      q * ∫ t in t₀..t₁, ⟪E (x t) t, v t⟫ := by
  rw [← intervalIntegral.integral_const_mul]
  refine sub_le_integral_of_ae_deriv_le ht (motion.energy_ac hc hm ht) (h.const_mul q) ?_
  filter_upwards [motion.energy_deriv hc hm, motion.energy_deriv_rest hc hm, motion.momentum_deriv,
    ae_deriv_eq_zero_of_zero p] with t h1 h2 h3 h4 hmem
  have h5 := mul_nonneg (motion.drag_nonneg t hmem) (sq_nonneg ‖v t‖)
  by_cases hp : p t = 0
  · rw [h2 hmem hp]
    -- the force vanishes, so the work of the electric field is the loss by the drag
    have h6 := h4 _ (h3 hmem) hp
    have h7 : ⟪v t, q • (E (x t) t + cross (v t) (B (x t) t)) - lam t • v t⟫ = 0 := by
      rw [h6, inner_zero_right]
    rw [inner_sub_right, real_inner_smul_right, inner_add_right, inner_cross_self, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at h7
    linarith
  · rw [h1 hmem hp]
    linarith

end HillasLimit
