-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Kinematics

/-!
# Steady electric fields without a curl
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

/-- The theorem `theorem_2_7` of `Paper/Main.lean`. -/
theorem theorem_2_7' {q c m B₀ E₀ R t₀ t₁ : ℝ} {B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}
    (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀) (ht : t₀ ≤ t₁)
    {region : Set Space} (diameter : ∀ a ∈ region, ∀ b ∈ region, dist a b ≤ 2 * R)
    (convex : Convex ℝ region) (stays : ∀ t ∈ Icc t₀ t₁, x t ∈ region)
    {F : Space → Space} (continuous : ContinuousOn F region) (bounded : ∀ a ∈ region, ‖F a‖ ≤ E₀)
    (no_curl : ∀ (g : ℝ → Space) (a b : ℝ), a ≤ b → AbsolutelyContinuousOnInterval g a b →
      (∀ s ∈ Icc a b, g s ∈ region) → g a = g b → ∫ s in a..b, ⟪F (g s), deriv g s⟫ = 0)
    (motion : IsMotion q c m (fun a _ => F a) B lam x p v t₀ t₁)
    (_fields : ∀ᵐ t, t ∈ Icc t₀ t₁ → ‖B (x t) t‖ ≤ B₀) :
    kineticEnergy c m (p t₁) (v t₁) - kineticEnergy c m (p t₀) (v t₀) ≤ q * E₀ * ‖x t₁ - x t₀‖ ∧
      q * E₀ * ‖x t₁ - x t₀‖ ≤ 2 * q * E₀ * R := by
  have h0 : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 ht
  have h1 : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 ht
  have ht' : t₁ ≤ t₁ + 1 := by linarith
  have hxc : ContinuousOn x (Icc t₀ t₁) := by
    have := motion.position_ac.continuousOn
    rwa [uIcc_of_le ht] at this
  have hvi : IntervalIntegrable v volume t₀ t₁ := by
    refine intervalIntegrable_of_ae_hasDerivAt motion.position_ac ?_
    filter_upwards [motion.position_deriv] with t h hmem
    exact h (by rw [uIoc_of_le ht] at hmem; exact Ioc_subset_Icc_self hmem)
  -- the work along the path
  have hwork : IntervalIntegrable (fun t => ⟪F (x t), v t⟫) volume t₀ t₁ := by
    refine (hvi.norm.const_mul E₀).mono_fun' ?_ ?_
    · rw [uIoc_of_le ht]
      refine AEStronglyMeasurable.inner ?_ ?_
      · exact ((continuous.comp hxc stays).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · have := hvi.aestronglyMeasurable
        exact this
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t hmem => ?_)
      rw [uIoc_of_le ht] at hmem
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (bounded _ (stays t (Ioc_subset_Icc_self hmem))) (norm_nonneg _))
  -- the straight way back
  set w : Space := x t₀ - x t₁ with hw
  let z : ℝ → Space := fun s => x t₁ + (s - t₁) • w
  have hzc : Continuous z := by fun_prop
  have hz : ∀ s ∈ Icc t₁ (t₁ + 1), z s ∈ region := fun s hs => by
    refine convex.add_smul_sub_mem (stays t₁ h1) (stays t₀ h0) ⟨?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  have hback : IntervalIntegrable (fun s => ⟪F (z s), w⟫) volume t₁ (t₁ + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht']
    exact (continuous.comp hzc.continuousOn hz).inner continuousOn_const
  -- the closed curve, as the integral of its velocity
  let G : ℝ → Space := fun s => if s ≤ t₁ then v s else w
  have hG1 : IntervalIntegrable G volume t₀ t₁ := by
    refine hvi.congr fun s hs => ?_
    rw [uIoc_of_le ht] at hs
    exact (ite_eq_left hs.2).symm
  have hG2 : IntervalIntegrable G volume t₁ (t₁ + 1) := by
    refine (intervalIntegrable_const (c := w)).congr fun s hs => ?_
    rw [uIoc_of_le ht'] at hs
    exact (ite_eq_right (not_le.2 hs.1)).symm
  have hG : IntervalIntegrable G volume t₀ (t₁ + 1) := hG1.trans hG2
  let g : ℝ → Space := fun s => x t₀ + ∫ u in t₀..s, G u
  have hle : t₀ ≤ t₁ + 1 := ht.trans ht'
  have hgac : AbsolutelyContinuousOnInterval g t₀ (t₁ + 1) :=
    (LipschitzWith.const (x t₀)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (absolutelyContinuousOnInterval_integral hG left_mem_uIcc)
  have hg1 : ∀ s ∈ Icc t₀ t₁, g s = x s := fun s hs => by
    have h2 : ∫ u in t₀..s, G u = ∫ u in t₀..s, v u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs.1] at hu
      exact ite_eq_left (hu.2.trans hs.2)
    have h3 : ∫ u in t₀..s, v u = x s - x t₀ := by
      refine integral_eq_sub_of_ae_hasDerivAt (ac_mono motion.position_ac le_rfl hs.1 hs.2) ?_
      filter_upwards [motion.position_deriv] with u hu hmem
      rw [uIoc_of_le hs.1] at hmem
      exact hu ⟨hmem.1.le, hmem.2.trans hs.2⟩
    simp only [g, h2, h3, add_sub_cancel]
  have hg2 : ∀ s ∈ Icc t₁ (t₁ + 1), g s = z s := fun s hs => by
    have h2 : ∫ u in t₁..s, G u = (s - t₁) • w := by
      rw [← intervalIntegral.integral_const]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
      rw [uIoc_of_le hs.1] at hu
      exact ite_eq_right (not_le.2 hu.1)
    have h3 := intervalIntegral.integral_add_adjacent_intervals hG1
      (hG2.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le ht']
        exact Icc_subset_Icc_right hs.2))
    have h4 : x t₀ + ∫ u in t₀..t₁, G u = x t₁ := hg1 t₁ h1
    simp only [g, z]
    rw [← h3, ← add_assoc, h4, h2]
  have hgreg : ∀ s ∈ Icc t₀ (t₁ + 1), g s ∈ region := fun s hs => by
    rcases le_total s t₁ with h2 | h2
    · rw [hg1 s ⟨hs.1, h2⟩]
      exact stays s ⟨hs.1, h2⟩
    · rw [hg2 s ⟨h2, hs.2⟩]
      exact hz s ⟨h2, hs.2⟩
  have hclosed : g t₀ = g (t₁ + 1) := by
    rw [hg1 t₀ h0, hg2 (t₁ + 1) (right_mem_Icc.2 ht')]
    simp only [z, hw]
    rw [add_sub_cancel_left, one_smul, add_sub_cancel]
  have hgd : ∀ᵐ s, s ∈ uIcc t₀ (t₁ + 1) → deriv g s = G s := by
    filter_upwards [hG.ae_hasDerivAt_integral] with s hs hmem
    exact ((hs hmem t₀ left_mem_uIcc).const_add (x t₀)).deriv
  -- the integral along the closed curve is zero
  have hzero := no_curl g t₀ (t₁ + 1) hle hgac hgreg hclosed
  have hI1 : ∀ᵐ s, s ∈ uIoc t₀ t₁ → ⟪F (g s), deriv g s⟫ = ⟪F (x s), v s⟫ := by
    filter_upwards [hgd] with s hs hmem
    rw [uIoc_of_le ht] at hmem
    rw [hs (by rw [uIcc_of_le hle]; exact ⟨hmem.1.le, hmem.2.trans ht'⟩),
      hg1 s (Ioc_subset_Icc_self hmem)]
    simp only [G, ite_eq_left hmem.2]
  have hI2 : ∀ᵐ s, s ∈ uIoc t₁ (t₁ + 1) → ⟪F (g s), deriv g s⟫ = ⟪F (z s), w⟫ := by
    filter_upwards [hgd] with s hs hmem
    rw [uIoc_of_le ht'] at hmem
    rw [hs (by rw [uIcc_of_le hle]; exact ⟨ht.trans hmem.1.le, hmem.2⟩),
      hg2 s (Ioc_subset_Icc_self hmem)]
    simp only [G, ite_eq_right (not_le.2 hmem.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hwork.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
        (by filter_upwards [hI1] with s hs hmem using (hs hmem).symm)))
      (hback.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
        (by filter_upwards [hI2] with s hs hmem using (hs hmem).symm))),
    intervalIntegral.integral_congr_ae hI1, intervalIntegral.integral_congr_ae hI2] at hzero
  have hbound : ‖∫ s in t₁..(t₁ + 1), ⟪F (z s), w⟫‖ ≤ E₀ * ‖w‖ := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₁ + 1)
      (f := fun s => ⟪F (z s), w⟫) (C := E₀ * ‖w‖) (fun s hs => by
        rw [uIoc_of_le ht'] at hs
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (bounded _ (hz s (Ioc_subset_Icc_self hs))) (norm_nonneg _)))
    simpa using h2
  have hwn : ‖w‖ = ‖x t₁ - x t₀‖ := norm_sub_rev _ _
  have hle_work : ∫ t in t₀..t₁, ⟪F (x t), v t⟫ ≤ E₀ * ‖x t₁ - x t₀‖ := by
    have h2 := (abs_le.1 (Real.norm_eq_abs _ ▸ hbound)).1
    rw [hwn] at h2
    linarith
  constructor
  · refine (motion.energy_le_work hq hc hm ht hwork).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle_work hq.le
  · have h2 := diameter _ (stays t₁ h1) _ (stays t₀ h0)
    rw [dist_eq_norm] at h2
    calc q * E₀ * ‖x t₁ - x t₀‖ ≤ q * E₀ * (2 * R) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * q * E₀ * R := by ring

end HillasLimit
