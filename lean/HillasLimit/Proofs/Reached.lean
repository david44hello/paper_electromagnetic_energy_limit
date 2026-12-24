-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.PlaneMotion
public import HillasLimit.Proofs.Planar
public import HillasLimit.Proofs.Slope
public import HillasLimit.Proofs.Unique

/-!
# Theorem 2.4 and the second part of Corollary 2.9
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

/-! ## A uniform field -/

/-- A field that is uniform in space obeys Maxwell's equations together with a constant uniform magnetic
field, without charge and with the current density `-ε₀ dE/dt`. -/
theorem maxwell_uniform {e : ℝ → Space} (he : ContDiff ℝ ∞ e) (b : Space) (ε₀ μ₀ : ℝ) :
    MaxwellEquations ε₀ μ₀ (fun _ t => e t) (fun _ _ => b) (fun _ _ => 0)
      (fun _ t => -(ε₀ • deriv e t)) := by
  have hcurl (w : Space) (a : Space) : curl (fun _ => w) a = 0 := by
    ext i
    fin_cases i <;> simp [curl]
  have hdiv (w : Space) (a : Space) : divergence (fun _ => w) a = 0 := by
    simp [divergence]
  exact
    { electric_space := fun t => differentiable_const _
      magnetic_space := fun t => differentiable_const _
      electric_time := fun a => he.differentiable (by simp)
      magnetic_time := fun a => differentiable_const _
      gauss := fun a t => by rw [hdiv, mul_zero]
      no_monopoles := fun a t => hdiv _ _
      faraday := fun a t => by rw [hcurl, deriv_const, neg_zero]
      ampere := fun a t => by rw [hcurl, neg_add_cancel, smul_zero] }

/-- The flow `E × B / B²` of an ideal plasma, for `E` at right angles to `B`. -/
theorem plasma_flow {E₀ B₀ : ℝ} (hB : 0 < B₀) {w b : Space} (hw : ‖w‖ ≤ E₀) (hb : ‖b‖ = B₀)
    (hwb : ⟪b, w⟫ = 0) :
    ‖(1 / B₀ ^ 2) • cross w b‖ ≤ E₀ / B₀ ∧ w + cross ((1 / B₀ ^ 2) • cross w b) b = 0 := by
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_cross_le w b
    rw [hb] at h1
    have h2 : ‖cross w b‖ ≤ E₀ * B₀ := h1.trans (mul_le_mul_of_nonneg_right hw hB.le)
    calc 1 / B₀ ^ 2 * ‖cross w b‖ ≤ 1 / B₀ ^ 2 * (E₀ * B₀) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E₀ / B₀ := by field_simp
  · rw [cross_smul_left, cross_anticomm (cross w b) b, cross_cross, hwb, real_inner_self_eq_norm_sq, hb,
      zero_smul, sub_zero, smul_neg, smul_smul, one_div_mul_cancel (by positivity), one_smul,
      add_neg_cancel]

/-! ## Change of units -/

variable {μ β T : ℝ} {X P ε : ℝ → ℂ}

theorem norm_unitVelocity_le (μ : ℝ) (z : ℂ) : ‖unitVelocity μ z‖ ≤ 1 := by
  unfold unitVelocity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg μ]

private theorem lipschitz_of_ae {f f' : ℝ → ℂ} {M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt f (f' t) t) (hb : ∀ t, ‖f' t‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal M) f (Icc 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht r hr => ?_
  wlog htr : r ≤ t generalizing t r
  · rw [dist_comm, dist_comm t r]
    exact this r hr t ht (le_of_not_ge htr)
  have h1 : ∫ u in r..t, f' u = f t - f r := by
    refine integral_eq_sub_of_ae_hasDerivAt (ac_mono hf hr.1 htr ht.2) ?_
    filter_upwards [hd] with u hu h
    rw [uIoc_of_le htr] at h
    exact hu ⟨hr.1.trans h.1.le, h.2.trans ht.2⟩
  rw [dist_eq_norm, ← h1, Real.coe_toNNReal _ hM, Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hb u

private theorem ae_scale {Q : ℝ → Prop} {k : ℝ} (hk : k ≠ 0) (h : ∀ᵐ t, Q t) : ∀ᵐ t, Q (k * t) := by
  rw [ae_iff] at h ⊢
  have : {t | ¬Q (k * t)} = (fun t => k * t) ⁻¹' {t | ¬Q t} := rfl
  rw [this, Real.volume_preimage_mul_left hk, h, mul_zero]

private theorem ac_scale {f : ℝ → ℂ} {K : NNReal} {k : ℝ} (hk : 0 < k) (hT : 0 ≤ T)
    (hf : LipschitzOnWith K f (Icc 0 T)) (z w : ℂ) :
    AbsolutelyContinuousOnInterval (fun t => z * (f (k * t) - w)) 0 (T / k) := by
  have hmaps : MapsTo (fun t : ℝ => k * t) (uIcc 0 (T / k)) (Icc 0 T) := by
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    refine ⟨mul_nonneg hk.le ht.1, ?_⟩
    have := mul_le_mul_of_nonneg_left ht.2 hk.le
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  have h1 : AbsolutelyContinuousOnInterval (fun t : ℝ => k * t) 0 (T / k) := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    fun_prop
  have h2 := hf.comp_absolutelyContinuousOnInterval hmaps h1
  have h3 : LipschitzWith (‖z‖₊) (fun u : ℂ => z * (u - w)) := by
    refine LipschitzWith.of_dist_le_mul fun u u' => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, sub_sub_sub_cancel_right]
    rfl
  exact h3.comp_absolutelyContinuousOnInterval h2

/-- Theorem 2.4 with a given direction `d` of the momentum at the end. -/
theorem exists_sharp_motion {q c m B₀ E₀ R ε' p₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m)
    (hB : 0 < B₀) (hE : 0 < E₀) (hR : 0 < R) (hε : 0 < ε') (hε' : ε' < 1) (hp : 0 < p₀)
    (hp' : p₀ < q * B₀ * R) {d : Space} (hd : ‖d‖ = 1) :
    ∃ (e : ℝ → Space) (b : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      ‖b‖ = B₀ ∧ ContDiff ℝ ∞ e ∧ (∀ t, ‖e t‖ ≤ E₀) ∧ (∀ t, ⟪b, e t⟫ = 0) ∧
      IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T ∧
      (∀ t ∈ Icc 0 T, p t ≠ 0) ∧ ‖p 0‖ = p₀ ∧ (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧
      (1 - ε') * limitConstant (E₀ / (c * B₀)) * (q * B₀ * R) ≤ ‖p T‖ ∧ p T = ‖p T‖ • d := by
  set β := E₀ / (c * B₀) with hβdef
  have hβ : 0 < β := by positivity
  set K := limitConstant β with hKdef
  have hK : 0 < K := massConstant_pos one_pos hβ
  -- the tolerance
  set η := min ((q * B₀ * R / p₀ - 1) / 2) (ε' * K / (1 + K)) with hηdef
  have hratio : 1 < q * B₀ * R / p₀ := by rwa [one_lt_div hp]
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : (1 + η) * p₀ < q * B₀ * R := by
    have : 1 + η < q * B₀ * R / p₀ := by
      have := min_le_left ((q * B₀ * R / p₀ - 1) / 2) (ε' * K / (1 + K))
      linarith
    rwa [lt_div_iff₀ hp] at this
  have hη2 : η * (1 + K) ≤ ε' * K := by
    have := min_le_right ((q * B₀ * R / p₀ - 1) / 2) (ε' * K / (1 + K))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the units of length and momentum
  set l := R / (1 + η) with hldef
  have hl : 0 < l := by positivity
  set k := q * B₀ * l with hkdef
  have hk : 0 < k := by positivity
  have hk1 : k * (1 + η) = q * B₀ * R := by
    rw [hkdef, hldef]
    field_simp
  obtain ⟨X, P, ε, T, h, hs, h0, hT, hball⟩ := exists_smooth_planeMotion (μ := m * c / k) (β := β)
    (η := η) (p := p₀ / k) (by positivity) hβ hη (by positivity) (by
      rw [div_lt_one hk]
      by_contra hlt
      push Not at hlt
      nlinarith [mul_le_mul_of_nonneg_right hlt (show 0 ≤ 1 + η by positivity)])
  have hPT : P T ≠ 0 := h.momentum_ne T (right_mem_Icc.2 h.nonneg)
  have hPT0 : 0 < ‖P T‖ := norm_pos_iff.2 hPT
  obtain ⟨e₁, e₂, h1, h2, h12, hframe⟩ := exists_frame hd (w := P T / (‖P T‖ : ℝ)) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hPT0.ne'])
  have hcl : 0 < c / l := by positivity
  have hclne : c / l ≠ 0 := hcl.ne'
  -- the bounds of the derivatives
  have hLX : LipschitzOnWith (Real.toNNReal 1) X (Icc 0 T) :=
    lipschitz_of_ae h.nonneg zero_le_one h.position_ac h.position_deriv
      fun t => norm_unitVelocity_le _ _
  have hLP : LipschitzOnWith (Real.toNNReal (β + 1)) P (Icc 0 T) := by
    refine lipschitz_of_ae h.nonneg (by positivity) h.momentum_ac h.momentum_deriv fun t => ?_
    refine (norm_add_le _ _).trans (add_le_add (h.field_le t) ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_unitVelocity_le _ _
  have hmem : ∀ t ∈ Icc 0 (T / (c / l)), c / l * t ∈ Icc 0 T := by
    intro t ht
    refine ⟨mul_nonneg hcl.le ht.1, ?_⟩
    have := mul_le_mul_of_nonneg_left ht.2 hcl.le
    rwa [mul_div_cancel₀ _ hclne] at this
  have hTT : c / l * (T / (c / l)) = T := mul_div_cancel₀ _ hclne
  have hclock (t : ℝ) : HasDerivAt (fun r : ℝ => c / l * r) (c / l) t := by
    simpa using (hasDerivAt_id t).const_mul (c / l)
  have hnp (z : ℂ) : ‖embed e₁ e₂ ((k : ℂ) * (z - 0))‖ = k * ‖z‖ := by
    rw [norm_embed h1 h2 h12, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  refine ⟨fun t => embed e₁ e₂ ((c * B₀ : ℝ) * ε (c / l * t)), -(B₀ • cross e₁ e₂),
    fun t => embed e₁ e₂ ((l : ℂ) * (X (c / l * t) - 1)),
    fun t => embed e₁ e₂ ((k : ℂ) * (P (c / l * t) - 0)),
    fun t => embed e₁ e₂ ((c : ℂ) * unitVelocity (m * c / k) (P (c / l * t))),
    T / (c / l), div_nonneg h.nonneg hcl.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, norm_cross_frame h1 h2 h12, mul_one, Real.norm_of_nonneg hB.le]
  · refine embed_contDiff ?_
    have : ContDiff ℝ ∞ fun t : ℝ => ε (c / l * t) := hs.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul this
  · intro t
    rw [norm_embed h1 h2 h12, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * B₀ * ‖ε (c / l * t)‖ ≤ c * B₀ * β :=
          mul_le_mul_of_nonneg_left (h.field_le _) (by positivity)
      _ = E₀ := by rw [hβdef]; field_simp
  · intro t
    have h3 : ⟪cross e₁ e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_self _ _
    have h4 : ⟪cross e₁ e₂, e₂⟫ = 0 := by
      rw [cross_anticomm, inner_neg_left, real_inner_comm, inner_cross_self, neg_zero]
    unfold embed
    rw [inner_neg_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h3, h4]
    simp
  · refine isMotion_of_plane h1 h2 h12 (q := q) (c := c) (m := m) (b := B₀)
      (X := fun t => (l : ℂ) * (X (c / l * t) - 1)) (P := fun t => (k : ℂ) * (P (c / l * t) - 0))
      (U := fun t => (c : ℂ) * unitVelocity (m * c / k) (P (c / l * t)))
      (ε := fun t => (c * B₀ : ℝ) * ε (c / l * t))
      (div_nonneg h.nonneg hcl.le) (fun t ht => ?_) (ac_scale hcl h.nonneg hLX _ _)
      (ac_scale hcl h.nonneg hLP _ _) ?_ ?_
    · -- the velocity that belongs to the momentum
      have hne := h.momentum_ne _ (hmem t ht)
      have hz : embed e₁ e₂ ((k : ℂ) * (P (c / l * t) - 0)) ≠ 0 := by
        rw [← norm_pos_iff, hnp]
        exact mul_pos hk (norm_pos_iff.2 hne)
      have hv := isVelocity_velocityOf hc hm hz
      have heq : velocityOf c m (embed e₁ e₂ ((k : ℂ) * (P (c / l * t) - 0))) =
          embed e₁ e₂ ((c : ℂ) * unitVelocity (m * c / k) (P (c / l * t))) := by
        rw [velocityOf, hnp, sub_zero, ← embed_real_mul]
        congr 1
        have h5 : √((k * ‖P (c / l * t)‖) ^ 2 + (m * c) ^ 2) =
            k * √(‖P (c / l * t)‖ ^ 2 + (m * c / k) ^ 2) := by
          rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
          congr 1
          field_simp
        have h6 : 0 < √(‖P (c / l * t)‖ ^ 2 + (m * c / k) ^ 2) := by
          have := norm_pos_iff.2 hne
          positivity
        rw [h5, unitVelocity]
        have h7 : ((√(‖P (c / l * t)‖ ^ 2 + (m * c / k) ^ 2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast h6.ne'
        have h8 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
        push_cast
        field_simp
      rwa [heq] at hv
    · filter_upwards [ae_scale hclne h.position_deriv] with t ht hmem'
      have h3 := (ht (hmem t hmem')).scomp t (hclock t)
      have h4 := (h3.sub_const (1 : ℂ)).const_mul (l : ℂ)
      refine h4.congr_deriv ?_
      rw [Complex.real_smul]
      have h8 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      push_cast
      field_simp
    · filter_upwards [ae_scale hclne h.momentum_deriv] with t ht hmem'
      have h3 := (ht (hmem t hmem')).scomp t (hclock t)
      have h4 := (h3.sub_const (0 : ℂ)).const_mul (k : ℂ)
      refine h4.congr_deriv ?_
      rw [Complex.real_smul, hkdef]
      have h8 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      push_cast
      field_simp
  · intro t ht
    simp only
    rw [← norm_pos_iff, hnp]
    exact mul_pos hk (norm_pos_iff.2 (h.momentum_ne _ (hmem t ht)))
  · simp only [mul_zero]
    rw [hnp, h0, mul_div_cancel₀ _ hk.ne']
  · intro t ht
    simp only
    rw [norm_embed h1 h2 h12, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    calc l * ‖X (c / l * t) - 1‖ ≤ l * (1 + η) :=
          mul_le_mul_of_nonneg_left (hball _ (hmem t ht)) hl.le
      _ = R := by rw [hldef]; field_simp
  · simp only [hTT]
    rw [hnp, ← hk1]
    have h3 : (1 - ε') * K * (1 + η) ≤ ‖P T‖ := by
      refine le_trans ?_ hT
      nlinarith [mul_pos hε hK, mul_pos (mul_pos hε hK) hη]
    calc (1 - ε') * K * (k * (1 + η)) = k * ((1 - ε') * K * (1 + η)) := by ring
      _ ≤ k * ‖P T‖ := mul_le_mul_of_nonneg_left h3 hk.le
  · simp only [hTT]
    rw [hnp, ← hframe, ← embed_real_mul, sub_zero]
    congr 1
    have h8 : ((‖P T‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hPT0.ne'
    push_cast
    field_simp

/-- The energy of a particle with a large momentum. -/
theorem momentum_le_energy {c m : ℝ} {P u : Space} (hc : 0 < c) (hm : 0 ≤ m)
    (h : IsVelocity c m P u) : ‖P‖ * c - m * c ^ 2 ≤ kineticEnergy c m P u := by
  rw [kineticEnergy_eq hc hm h, energyOf]
  have : ‖P‖ * c ≤ √((‖P‖ * c) ^ 2 + (m * c ^ 2) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (m * c ^ 2)])
  linarith

/-- Theorem 2.4. -/
theorem theorem_2_4' {q c m B₀ E₀ R ε p₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀)
    (hE : 0 < E₀) (hR : 0 < R) (hε : 0 < ε) (hε' : ε < 1) (hp : 0 < p₀) (hp' : p₀ < q * B₀ * R) :
    ∃ (e : ℝ → Space) (b : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      ‖b‖ = B₀ ∧ ContDiff ℝ ∞ e ∧ (∀ t, ‖e t‖ ≤ E₀) ∧
      (∀ ε₀ μ₀ : ℝ, MaxwellEquations ε₀ μ₀ (fun _ t => e t) (fun _ _ => b) (fun _ _ => 0)
        (fun _ t => -(ε₀ • deriv e t))) ∧
      IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T ∧
      ‖p 0‖ = p₀ ∧
      (∀ x' p' v' : ℝ → Space, IsMotion q c m (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x' p' v' 0 T →
        x' 0 = x 0 → p' 0 = p 0 → ∀ t ∈ Icc 0 T, x' t = x t ∧ p' t = p t) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧
      (1 - ε) * limitConstant (E₀ / (c * B₀)) * (q * B₀ * R) ≤ ‖p T‖ ∧
      (1 - ε) * limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) - m * c ^ 2 ≤
        kineticEnergy c m (p T) (v T) ∧
      (E₀ < c * B₀ → ∀ t, ‖(1 / B₀ ^ 2) • cross (e t) b‖ ≤ E₀ / B₀ ∧
        e t + cross ((1 / B₀ ^ 2) • cross (e t) b) b = 0) := by
  obtain ⟨e, b, x, p, v, T, hT, hb, he, hEe, hort, motion, hne, h0, hball, hK, -⟩ :=
    exists_sharp_motion hq hc hm hB hE hR hε hε' hp hp' (d := EuclideanSpace.single 0 1) (by simp)
  refine ⟨e, b, x, p, v, T, hT, hb, he, hEe, fun ε₀ μ₀ => maxwell_uniform he b ε₀ μ₀, motion, h0,
    fun _ _ _ h' hx hp => motion_unique hc hm hT motion h' hx hp hne, hball, hK, ?_,
    fun _ t => plasma_flow hB (hEe t) hb (hort t)⟩
  have h1 := momentum_le_energy hc hm (motion.velocity T (right_mem_Icc.2 hT))
  have h2 := mul_le_mul_of_nonneg_right hK hc.le
  refine le_trans ?_ h1
  linarith

/-- The second part of Corollary 2.9. -/
theorem corollary_2_9_reached' {q c m B₀ E₀ R ε δ : ℝ} {V : Space} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m)
    (hB : 0 < B₀) (hE : 0 < E₀) (hR : 0 < R) (hV : ‖V‖ < c) (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∃ (E B : Space → ℝ → Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      IsMotion q c m E B (fun _ => 0) x p v 0 T ∧ (∀ a t, ‖E a t‖ ≤ E₀ ∧ ‖B a t‖ ≤ B₀) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ 0 < ‖p 0‖ ∧ ‖p 0‖ < δ ∧
      (1 - ε) * (lorentzFactor c V * (1 + ‖V‖ / c) * (limitConstant (E₀ / (c * B₀)) *
        (q * c * B₀ * R))) ≤ observedEnergy c V (m * c ^ 2 + kineticEnergy c m (p T) (v T)) (p T) := by
  obtain ⟨d, hd, hVd⟩ : ∃ d : Space, ‖d‖ = 1 ∧ V = ‖V‖ • d := by
    by_cases h : V = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have : 0 < ‖V‖ := norm_pos_iff.2 h
      refine ⟨‖V‖⁻¹ • V, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']
      · rw [smul_smul, mul_inv_cancel₀ this.ne', one_smul]
  have hS : 0 < q * B₀ * R := by positivity
  have hp : 0 < min (δ / 2) (q * B₀ * R / 2) := by positivity
  obtain ⟨e, b, x, p, v, T, hT, hb, -, hEe, -, motion, -, h0, hball, hK, hdir⟩ :=
    exists_sharp_motion hq hc hm hB hE hR hε hε' hp
      ((min_le_right _ _).trans_lt (by linarith)) hd
  refine ⟨fun _ t => e t, fun _ _ => b, x, p, v, T, hT, motion, fun _ t => ⟨hEe t, hb.le⟩, hball,
    by rw [h0]; exact hp, by rw [h0]; exact (min_le_left _ _).trans_lt (by linarith), ?_⟩
  have h1 := momentum_le_energy hc hm (motion.velocity T (right_mem_Icc.2 hT))
  have h2 : ⟪V, p T⟫ = ‖V‖ * ‖p T‖ := by
    conv_lhs => rw [hVd, hdir]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hd]
    ring
  have h3 : 0 ≤ lorentzFactor c V := by
    unfold lorentzFactor
    positivity
  unfold observedEnergy
  rw [h2]
  have h4 : (1 - ε) * (lorentzFactor c V * (1 + ‖V‖ / c) * (limitConstant (E₀ / (c * B₀)) *
      (q * c * B₀ * R))) = lorentzFactor c V * ((c + ‖V‖) *
        ((1 - ε) * limitConstant (E₀ / (c * B₀)) * (q * B₀ * R))) := by
    field_simp
  rw [h4]
  refine mul_le_mul_of_nonneg_left ?_ h3
  have h5 := mul_le_mul_of_nonneg_left hK (show 0 ≤ c + ‖V‖ by positivity)
  linarith

end HillasLimit
