-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Smooth

/-!
# Smooth fields close to a given field
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology ContDiff Convolution

private noncomputable def bumpSeq (k : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (k + 1 : ℝ)
  rOut := 2 / (k + 1 : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < k + 1 := by positivity
    exact div_lt_div_of_pos_right (by norm_num) h

private noncomputable def smoothApprox (ε : ℝ → ℂ) (k : ℕ) : ℝ → ℂ :=
  ((bumpSeq k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ε

private lemma locInt_of_bounded {β : ℝ} {ε : ℝ → ℂ} (hε : Measurable ε)
    (bound : ∀ t, ‖ε t‖ ≤ β) : LocallyIntegrable ε volume := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine IntegrableOn.of_bound measure_Ioo_lt_top hε.aestronglyMeasurable β ?_
  exact Eventually.of_forall fun t => bound t

private lemma smoothApprox_contDiff {β : ℝ} {ε : ℝ → ℂ} (hε : Measurable ε)
    (bound : ∀ t, ‖ε t‖ ≤ β) (k : ℕ) : ContDiff ℝ ∞ (smoothApprox ε k) := by
  exact (bumpSeq k).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bumpSeq k).contDiff_normed (locInt_of_bounded hε bound)

private lemma smoothApprox_bound {β : ℝ} {ε : ℝ → ℂ} (hβ : 0 ≤ β) (hε : Measurable ε)
    (bound : ∀ t, ‖ε t‖ ≤ β) (k : ℕ) (t : ℝ) : ‖smoothApprox ε k t‖ ≤ β := by
  unfold smoothApprox convolution
  simp only [ContinuousLinearMap.lsmul_apply]
  calc
    ‖∫ s, (bumpSeq k).normed volume s • ε (t - s)‖
      ≤ ∫ s, ‖(bumpSeq k).normed volume s • ε (t - s)‖ := norm_integral_le_integral_norm _
    _ = ∫ s, (bumpSeq k).normed volume s * ‖ε (t - s)‖ := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg ((bumpSeq k).nonneg_normed s)]
    _ ≤ ∫ s, (bumpSeq k).normed volume s * β := by
        refine integral_mono_of_nonneg ?_ ?_ ?_
        · exact Eventually.of_forall fun s => mul_nonneg ((bumpSeq k).nonneg_normed s) (norm_nonneg _)
        · exact ((bumpSeq k).integrable_normed).mul_const β
        · exact Eventually.of_forall fun s =>
            mul_le_mul_of_nonneg_left (bound (t - s)) ((bumpSeq k).nonneg_normed s)
    _ = (∫ s, (bumpSeq k).normed volume s) * β := integral_mul_const β _
    _ = 1 * β := by rw [(bumpSeq k).integral_normed]
    _ = β := one_mul β

private lemma smoothApprox_ae_tendsto {β : ℝ} {ε : ℝ → ℂ} (hε : Measurable ε)
    (bound : ∀ t, ‖ε t‖ ≤ β) :
    ∀ᵐ t, Tendsto (fun k => smoothApprox ε k t) atTop (𝓝 (ε t)) := by
  have hli := locInt_of_bounded hε bound
  have hOut : Tendsto (fun k => (bumpSeq k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => (2 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0)
    have h1 : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hK : ∀ᶠ k : ℕ in atTop, (bumpSeq k).rOut ≤ 2 * (bumpSeq k).rIn := by
    refine Eventually.of_forall fun k => ?_
    change (2 : ℝ) / ((k : ℝ) + 1) ≤ 2 * (1 / ((k : ℝ) + 1))
    exact le_of_eq (mul_one_div (2 : ℝ) ((k : ℝ) + 1)).symm
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hOut hK hli

/-- A bounded measurable field is close to a smooth field with the same bound. -/
theorem exists_smooth_field {β T η : ℝ} {ε : ℝ → ℂ} (hT : 0 ≤ T) (hη : 0 < η) (hε : Measurable ε)
    (bound : ∀ t, ‖ε t‖ ≤ β) :
    ∃ ε' : ℝ → ℂ, ContDiff ℝ ∞ ε' ∧ (∀ t, ‖ε' t‖ ≤ β) ∧ ∫ t in (0 : ℝ)..T, ‖ε t - ε' t‖ ≤ η := by
  have hβ : 0 ≤ β := le_trans (norm_nonneg (ε 0)) (bound 0)
  have hae : ∀ᵐ t, t ∈ uIoc 0 T →
      Tendsto (fun k => ‖ε t - smoothApprox ε k t‖) atTop (𝓝 0) := by
    filter_upwards [smoothApprox_ae_tendsto hε bound] with t ht _
    have h1 : Tendsto (fun k => ε t - smoothApprox ε k t) atTop (𝓝 (ε t - ε t)) :=
      tendsto_const_nhds.sub ht
    rw [sub_self] at h1
    simpa using h1.norm
  have hmeas : ∀ k, AEStronglyMeasurable (fun t => ‖ε t - smoothApprox ε k t‖)
      (volume.restrict (uIoc 0 T)) := by
    intro k
    have hc : Measurable (smoothApprox ε k) :=
      (smoothApprox_contDiff hε bound k).continuous.measurable
    exact (hε.sub hc).norm.aestronglyMeasurable
  have hdom : ∀ k, ∀ᵐ t, t ∈ uIoc 0 T → ‖‖ε t - smoothApprox ε k t‖‖ ≤ 2 * β := by
    intro k
    refine Eventually.of_forall fun t _ => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖ε t - smoothApprox ε k t‖ ≤ ‖ε t‖ + ‖smoothApprox ε k t‖ := norm_sub_le _ _
      _ ≤ β + β := add_le_add (bound t) (smoothApprox_bound hβ hε bound k t)
      _ = 2 * β := by ring
  have hint_dom : IntervalIntegrable (fun _ : ℝ => 2 * β) volume 0 T :=
    intervalIntegrable_const
  have htend : Tendsto (fun k => ∫ t in (0 : ℝ)..T, ‖ε t - smoothApprox ε k t‖) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * β) (Eventually.of_forall hmeas) (Eventually.of_forall hdom) hint_dom hae
    simpa using h
  have hev : ∀ᶠ k in atTop, ∫ t in (0 : ℝ)..T, ‖ε t - smoothApprox ε k t‖ < η :=
    htend.eventually (gt_mem_nhds hη)
  rcases hev.exists with ⟨k, hk⟩
  exact ⟨smoothApprox ε k, smoothApprox_contDiff hε bound k,
    smoothApprox_bound hβ hε bound k, le_of_lt hk⟩

end HillasLimit
