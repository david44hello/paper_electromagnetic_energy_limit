-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Defs.Main
public import HillasLimit.Proofs.Calculus

/-!
# The angle between two directions of flight is at most the turning between them
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

/-- For unit vectors the angle is at most `π/2` times the distance. -/
theorem angle_le_norm_sub {u w : Space} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    InnerProductGeometry.angle u w ≤ Real.pi / 2 * ‖u - w‖ := by
  set α := InnerProductGeometry.angle u w with hα
  have h0 : 0 ≤ α := InnerProductGeometry.angle_nonneg u w
  have hπ : α ≤ Real.pi := InnerProductGeometry.angle_le_pi u w
  have h1 : ⟪u, w⟫ = Real.cos α := by
    rw [hα, InnerProductGeometry.cos_angle, hu, hw]
    simp
  have h2 : ‖u - w‖ ^ 2 = (2 * Real.sin (α / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hu, hw, h1]
    have h3 := Real.cos_sq (α / 2)
    have h4 := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h3
    nlinarith
  have h5 : 0 ≤ Real.sin (α / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h6 : ‖u - w‖ = 2 * Real.sin (α / 2) := by
    rwa [sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h2
  have h7 := Real.mul_le_sin (x := α / 2) (by linarith) (by linarith)
  rw [h6]
  have h8 : 2 / Real.pi * (α / 2) * Real.pi = α := by
    have := Real.pi_pos.ne'
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h7 Real.pi_pos.le]

/-- For an absolutely continuous curve `n` of unit vectors, the angle between `n a` and `n b` is at most
the integral of `|n'|`. -/
theorem angle_le_integral {n : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hn : AbsolutelyContinuousOnInterval n a b) (unit : ∀ t ∈ Icc a b, ‖n t‖ = 1) :
    InnerProductGeometry.angle (n a) (n b) ≤ ∫ t in a..b, ‖deriv n t‖ := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  set e := n a with he
  have hen : ‖e‖ = 1 := unit a ha
  -- the angle to the first direction is absolutely continuous
  have hlip : LipschitzOnWith (Real.toNNReal (Real.pi / 2))
      (fun u : Space => InnerProductGeometry.angle e u) {u | ‖u‖ = 1} := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have h1 := InnerProductGeometry.angle_le_angle_add_angle e u w
    have h2 := InnerProductGeometry.angle_le_angle_add_angle e w u
    have h3 := angle_le_norm_sub hu hw
    rw [InnerProductGeometry.angle_comm w u] at h2
    rw [abs_le]
    constructor <;> linarith
  have hac : AbsolutelyContinuousOnInterval (fun t => InnerProductGeometry.angle e (n t)) a b := by
    refine hlip.comp_absolutelyContinuousOnInterval (fun t ht => ?_) hn
    rw [uIcc_of_le hab] at ht
    exact unit t ht
  have hint : IntervalIntegrable (fun t => ‖deriv n t‖) volume a b := (intervalIntegrable_deriv hn).norm
  have hna : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have key := sub_le_integral_of_ae_deriv_le hab hac hint (by
    filter_upwards [ae_hasDerivAt_deriv hn, hac.ae_differentiableAt, hna, hnb] with t h1 h2 hta htb ht
    have hu : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hI : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have hd := h1 hu
    have hφ := (h2 hu).hasDerivAt
    have hnt : ‖n t‖ = 1 := unit t ht
    set φ := fun r => InnerProductGeometry.angle e (n r) with hφdef
    -- the cosine of the angle
    have hcos : ∀ r ∈ Icc a b, Real.cos (φ r) = ⟪e, n r⟫ := fun r hr => by
      rw [hφdef, InnerProductGeometry.cos_angle, hen, unit r hr]
      simp
    have hf : HasDerivAt (fun r => ⟪e, n r⟫) ⟪e, deriv n t⟫ t := by
      have := (hasDerivAt_const t e).inner ℝ hd
      simpa using this
    have hc := hφ.cos
    have heq : (fun r => Real.cos (φ r)) =ᶠ[𝓝 t] fun r => ⟪e, n r⟫ := by
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with r hr using hcos r (Ioo_subset_Icc_self hr)
    have h3 : -Real.sin (φ t) * deriv φ t = ⟪e, deriv n t⟫ :=
      (hc.congr_of_eventuallyEq heq.symm).unique hf
    -- `n'` is orthogonal to `n`
    have h4 : ⟪n t, deriv n t⟫ = 0 := by
      have h5 : HasDerivAt (fun r => ‖n r‖ ^ 2) (2 * ⟪n t, deriv n t⟫) t := hd.norm_sq
      have h6 : (fun r => ‖n r‖ ^ 2) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hI.1 hI.2] with r hr
        rw [unit r (Ioo_subset_Icc_self hr), one_pow]
      have h7 := (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_const t (1 : ℝ))
      linarith
    have hs0 : 0 ≤ Real.sin (φ t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    rcases hs0.eq_or_lt with hs | hs
    · -- the angle is `0` or `π`, its least or its largest value
      have h8 : φ t = 0 ∨ φ t = Real.pi := by
        by_contra hne
        push Not at hne
        have := Real.sin_pos_of_pos_of_lt_pi
          (lt_of_le_of_ne (InnerProductGeometry.angle_nonneg e (n t)) (Ne.symm hne.1))
          (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi e (n t)) hne.2)
        exact absurd hs this.ne
      have h9 : deriv φ t = 0 := by
        rcases h8 with h8 | h8
        · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => ?_)
          rw [h8]
          exact InnerProductGeometry.angle_nonneg _ _
        · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun r => ?_)
          rw [h8]
          exact InnerProductGeometry.angle_le_pi _ _
      rw [h9]
      exact norm_nonneg _
    · -- `⟪e, n'⟫ = ⟪e - cos φ n, n'⟫`, and `|e - cos φ n| = sin φ`
      have h10 : ⟪e, deriv n t⟫ = ⟪e - Real.cos (φ t) • n t, deriv n t⟫ := by
        rw [inner_sub_left, real_inner_smul_left, h4, mul_zero, sub_zero]
      have h11 : ‖e - Real.cos (φ t) • n t‖ = Real.sin (φ t) := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hs0, norm_sub_sq_real, real_inner_smul_right, norm_smul, hnt,
          hen, ← hcos t ht, Real.norm_eq_abs, mul_one, sq_abs]
        have := Real.sin_sq_add_cos_sq (φ t)
        nlinarith
      have h12 := abs_real_inner_le_norm (e - Real.cos (φ t) • n t) (deriv n t)
      rw [← h10, h11, ← h3, abs_mul, abs_neg, abs_of_pos hs] at h12
      exact (le_abs_self _).trans (le_of_mul_le_mul_left h12 hs))
  have hzero : InnerProductGeometry.angle e (n a) = 0 := by
    rw [← he]
    refine InnerProductGeometry.angle_self ?_
    rw [← norm_pos_iff, hen]
    exact one_pos
  simp only [hzero, sub_zero] at key
  exact key

/-- The same with the scalar product: it is at least the cosine of the turning. -/
theorem cos_integral_le_inner {n : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hn : AbsolutelyContinuousOnInterval n a b) (unit : ∀ t ∈ Icc a b, ‖n t‖ = 1)
    (h : ∫ t in a..b, ‖deriv n t‖ ≤ Real.pi) :
    Real.cos (∫ t in a..b, ‖deriv n t‖) ≤ ⟪n a, n b⟫ := by
  have h1 : ⟪n a, n b⟫ = Real.cos (InnerProductGeometry.angle (n a) (n b)) := by
    rw [InnerProductGeometry.cos_angle, unit a (left_mem_Icc.2 hab), unit b (right_mem_Icc.2 hab)]
    simp
  rw [h1]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) h
    (angle_le_integral hab hn unit)

end HillasLimit
