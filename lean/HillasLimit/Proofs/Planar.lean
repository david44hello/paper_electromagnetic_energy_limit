-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Energy

/-!
# Motion in a plane at right angles to a uniform magnetic field

The plane is spanned by two orthogonal unit vectors and written with complex numbers. The field
`-b (e₁ × e₂)` turns the velocity to the left: `v × B = b i v`.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- The point `x₁ e₁ + x₂ e₂` of the plane for the complex number `x₁ + i x₂`. -/
noncomputable def embed (e₁ e₂ : Space) (z : ℂ) : Space := z.re • e₁ + z.im • e₂

variable {e₁ e₂ : Space}

theorem embed_add (z w : ℂ) : embed e₁ e₂ (z + w) = embed e₁ e₂ z + embed e₁ e₂ w := by
  simp only [embed, Complex.add_re, Complex.add_im]
  module

theorem embed_sub (z w : ℂ) : embed e₁ e₂ (z - w) = embed e₁ e₂ z - embed e₁ e₂ w := by
  simp only [embed, Complex.sub_re, Complex.sub_im]
  module

theorem embed_real_mul (k : ℝ) (z : ℂ) : embed e₁ e₂ (k * z) = k • embed e₁ e₂ z := by
  simp only [embed, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  module

theorem norm_embed (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (z : ℂ) :
    ‖embed e₁ e₂ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), embed, norm_add_sq_real, norm_smul, norm_smul, h1, h2,
    real_inner_smul_left, real_inner_smul_right, h12, Complex.sq_norm, Complex.normSq_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

theorem embed_lipschitz (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    LipschitzWith 1 (embed e₁ e₂) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm, ← embed_sub, norm_embed h1 h2 h12]
  simp

theorem embed_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun r => embed e₁ e₂ (g r)) (embed e₁ e₂ g') t := by
  have hr : HasDerivAt (fun r => (g r).re) g'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi : HasDerivAt (fun r => (g r).im) g'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (hr.smul_const e₁).add (hi.smul_const e₂)

theorem embed_contDiff {g : ℝ → ℂ} {k : WithTop ℕ∞} (h : ContDiff ℝ k g) :
    ContDiff ℝ k (fun r => embed e₁ e₂ (g r)) := by
  have hr : ContDiff ℝ k (fun r => (g r).re) := Complex.reCLM.contDiff.comp h
  have hi : ContDiff ℝ k (fun r => (g r).im) := Complex.imCLM.contDiff.comp h
  exact (hr.smul contDiff_const).add (hi.smul contDiff_const)

theorem norm_cross_frame (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    ‖cross e₁ e₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_cross_sq, h1, h2, h12]
  norm_num

/-- The magnetic field `-b (e₁ × e₂)` turns every vector of the plane to the left. -/
theorem cross_embed (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (b : ℝ) (z : ℂ) :
    cross (embed e₁ e₂ z) (-(b • cross e₁ e₂)) = embed e₁ e₂ (b * (Complex.I * z)) := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have e1 : ⟪embed e₁ e₂ z, e₂⟫ = z.im := by
    rw [embed, inner_add_left, real_inner_smul_left, real_inner_smul_left, h12,
      real_inner_self_eq_norm_sq, h2]
    ring
  have e2 : ⟪embed e₁ e₂ z, e₁⟫ = z.re := by
    rw [embed, inner_add_left, real_inner_smul_left, real_inner_smul_left, h21,
      real_inner_self_eq_norm_sq, h1]
    ring
  rw [← neg_smul, cross_smul_right, cross_cross, e1, e2, embed_real_mul]
  simp only [embed, Complex.I_mul_re, Complex.I_mul_im]
  module

/-- A plane motion without drag is a motion in space. -/
theorem isMotion_of_plane (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {q c m b T : ℝ} {X P U ε : ℝ → ℂ} (hT : 0 ≤ T)
    (velocity : ∀ t ∈ Icc 0 T, IsVelocity c m (embed e₁ e₂ (P t)) (embed e₁ e₂ (U t)))
    (hX : AbsolutelyContinuousOnInterval X 0 T) (hP : AbsolutelyContinuousOnInterval P 0 T)
    (dX : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt X (U t) t)
    (dP : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt P (q * (ε t + b * (Complex.I * U t))) t) :
    IsMotion q c m (fun _ t => embed e₁ e₂ (ε t)) (fun _ _ => -(b • cross e₁ e₂)) (fun _ => 0)
      (fun t => embed e₁ e₂ (X t)) (fun t => embed e₁ e₂ (P t)) (fun t => embed e₁ e₂ (U t)) 0 T :=
  { velocity := velocity
    drag_nonneg := fun _ _ => le_rfl
    position_ac := (embed_lipschitz h1 h2 h12).comp_absolutelyContinuousOnInterval hX
    momentum_ac := (embed_lipschitz h1 h2 h12).comp_absolutelyContinuousOnInterval hP
    position_deriv := by
      filter_upwards [dX] with t ht h using embed_hasDerivAt (ht h)
    momentum_deriv := by
      filter_upwards [dP] with t ht h
      refine (embed_hasDerivAt (e₁ := e₁) (e₂ := e₂) (ht h)).congr_deriv ?_
      rw [cross_embed h1 h2 h12, zero_smul, sub_zero, ← embed_add, ← embed_real_mul] }

/-- For every unit vector there is a unit vector at right angles to it. -/
theorem exists_orthogonal_unit (d : Space) : ∃ f : Space, ‖f‖ = 1 ∧ ⟪d, f⟫ = 0 := by
  have hfin : Module.finrank ℝ (ℝ ∙ d) < Module.finrank ℝ Space := by
    have h := finrank_span_le_card (R := ℝ) ({d} : Set Space)
    simp only [toFinset_singleton, Finset.card_singleton] at h
    refine h.trans_lt ?_
    simp
  have hne : (ℝ ∙ d)ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    rw [h, finrank_top] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  refine ⟨‖g‖⁻¹ • g, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn.ne']
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hg, mul_zero]

/-- For every unit vector `d` and every unit complex number `w` there is an orthonormal pair in which
`w` stands for `d`. -/
theorem exists_frame {d : Space} (hd : ‖d‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ e₁ e₂ : Space, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ embed e₁ e₂ w = d := by
  obtain ⟨f, hf, hdf⟩ := exists_orthogonal_unit d
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]
  have hfd : ⟪f, d⟫ = 0 := by rw [real_inner_comm, hdf]
  refine ⟨embed d f ⟨w.re, -w.im⟩, embed d f ⟨w.im, w.re⟩, ?_, ?_, ?_, ?_⟩
  · rw [norm_embed hd hf hdf, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    simp only
    linarith
  · rw [norm_embed hd hf hdf, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    simp only
    linarith
  · simp only [embed, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hdf,
      hfd, real_inner_self_eq_norm_sq, hd, hf]
    ring
  · simp only [embed]
    have : w.re • (w.re • d + -w.im • f) + w.im • (w.im • d + w.re • f) =
        (w.re * w.re + w.im * w.im) • d := by module
    rw [this, hw2, one_smul]

end HillasLimit
