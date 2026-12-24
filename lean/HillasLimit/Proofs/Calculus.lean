-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
The first six theorems are taken, some of them shortened, from Tau Ceti
(TauCeti/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean),
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib

/-!
# Absolutely continuous curves in a finite-dimensional space
-/

@[expose] public section

open MeasureTheory Set Filter

namespace HillasLimit

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ V : ℝ → F} {a b : ℝ}

/-- The almost-everywhere derivative of an absolutely continuous curve is integrable. -/
theorem intervalIntegrable_of_ae_hasDerivAt [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) :
    IntervalIntegrable V volume a b := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  rw [intervalIntegrable_iff, IntegrableOn, ← e.integrable_comp_iff,
    integrable_pi_iff]
  intro i
  let L : F →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (e : F →L[ℝ] _)
  refine (intervalIntegrable_iff.1
    (L.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).intervalIntegrable_deriv).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hV] with t ht hmem
  exact (L.hasFDerivAt.comp_hasDerivAt t (ht hmem)).deriv

/-- An absolutely continuous curve is differentiable at almost every time. -/
theorem ae_hasDerivAt_deriv [FiniteDimensional ℝ F] (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt γ (deriv γ t) t := by
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact (ht hmem).hasDerivAt

/-- The derivative of an absolutely continuous curve is integrable. -/
theorem intervalIntegrable_deriv [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b) : IntervalIntegrable (deriv γ) volume a b := by
  apply intervalIntegrable_of_ae_hasDerivAt hγ
  filter_upwards [ae_hasDerivAt_deriv hγ] with t ht hmem
  exact ht (uIoc_subset_uIcc hmem)

/-- The fundamental theorem of calculus for the almost-everywhere derivative. -/
theorem integral_eq_sub_of_ae_hasDerivAt [FiniteDimensional ℝ F]
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (V t) t) :
    ∫ t in a..b, V t = γ b - γ a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
  rw [← g.intervalIntegral_comp_comm (intervalIntegrable_of_ae_hasDerivAt hγ hV), map_sub]
  have h := (g.lipschitzWith.comp_absolutelyContinuousOnInterval hγ).integral_deriv_eq_sub
  simp only [Function.comp_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hV] with t ht hmem
  exact ((g.hasFDerivAt.comp_hasDerivAt t (ht hmem)).deriv).symm

/-- An indefinite integral is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_integral {f : ℝ → F} {c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ v in c..t, f v) a b := by
  have hn := hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hn
  have he : ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    Filter.eventually_inf_principal.mpr (by simp)
  filter_upwards [he] with E hE
  apply Finset.sum_le_sum
  intro i hi
  have hx := hf.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).1)
  have hy := hf.mono_set (uIcc_subset_uIcc hc (hE.1 i hi).2)
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left hx hy,
    Real.dist_eq, intervalIntegral.integral_interval_sub_left hx.norm hy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- A continuous curve with an integrable derivative outside a countable set is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_of_hasDerivAt_off_countable [CompleteSpace F]
    {f f' : ℝ → F} {s : Set ℝ} (hf : ContinuousOn f (uIcc a b))
    (hs : s.Countable)
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) : AbsolutelyContinuousOnInterval f a b := by
  have hbase : min a b ∈ uIcc a b := ⟨le_rfl, min_le_max⟩
  have hI := absolutelyContinuousOnInterval_integral hi hbase
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f (min a b)) a b :=
    (LipschitzWith.const (f (min a b))).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add hI).congr
  intro t ht
  have hsub : uIcc (min a b) t ⊆ uIcc a b := uIcc_subset_uIcc hbase ht
  have hFTC := integral_eq_of_hasDerivAt_off_countable f f' hs (hf.mono hsub)
    (fun u hu ↦ hd u ⟨⟨by simpa only [min_eq_left ht.1] using hu.1.1,
      (by simpa only [max_eq_right ht.1] using hu.1.2 : u < t).trans_le ht.2⟩, hu.2⟩)
    (hi.mono_set hsub)
  change f (min a b) + (∫ u in min a b..t, f' u) = f t
  rw [hFTC]
  abel

end

/-- If the derivative of an absolutely continuous function is at most `g` at almost every time, the
function grows by at most the integral of `g`. -/
theorem sub_le_integral_of_ae_deriv_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ t, t ∈ Icc a b → deriv f t ≤ g t) : f b - f a ≤ ∫ t in a..b, g t := by
  rw [← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv hg ?_
  exact (ae_restrict_iff' measurableSet_Icc).2 h

/-- An absolutely continuous function whose derivative is nonnegative at almost every time does not
fall. -/
theorem le_of_ae_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t, t ∈ Icc a b → 0 ≤ deriv f t) : f a ≤ f b := by
  rw [← sub_nonneg, ← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  exact (ae_restrict_iff' measurableSet_Icc).2 h

/-- A part of an interval on which a function is absolutely continuous. -/
theorem ac_mono {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {a b s t : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    AbsolutelyContinuousOnInterval f s t := by
  refine hf.mono ?_
  rw [uIcc_of_le hst, uIcc_of_le (has.trans (hst.trans htb))]
  exact Icc_subset_Icc has htb

end HillasLimit
