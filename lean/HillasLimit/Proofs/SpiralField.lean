-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Planar

/-!
# The spiral of Theorem 2.8
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

private lemma ac_of_hasDerivAt {f f' : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc 0 T)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  refine absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (f' := f') (s := ∅) ?_
    countable_empty (fun t ht => ?_) ?_
  · rw [uIcc_of_le hT]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [min_eq_left hT, max_eq_right hT] at ht
    exact hd t (Ioo_subset_Icc_self ht.1)
  · apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]

/-- The direction `e^{iθ}` with `θ = ln(w + k t) / β` turns at the rate `k / (β (w + k t))`. -/
private lemma hasDerivAt_direction {w k β t : ℝ} (hρ : 0 < w + k * t) :
    HasDerivAt (fun s : ℝ => Complex.exp (((Real.log (w + k * s) / β : ℝ) : ℂ) * Complex.I))
      (((k / (w + k * t) / β : ℝ) : ℂ) * Complex.I *
        Complex.exp (((Real.log (w + k * t) / β : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => w + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add w
  have h2 : HasDerivAt (fun s : ℝ => Real.log (w + k * s) / β) (k / (w + k * t) / β) t :=
    (h1.log hρ.ne').div_const β
  have h3 := (h2.ofReal_comp.mul_const Complex.I).cexp
  exact h3.congr_deriv (mul_comm _ _)

/-- The theorem `theorem_2_8_spiral` of `Paper/Main.lean`. -/
theorem theorem_2_8_spiral' {q c B₀ E₀ R W₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hB : 0 < B₀) (hE : 0 < E₀)
    (hR : 0 < R) (hW : 0 < W₀) (hW' : W₀ ≤ √(1 + (E₀ / (c * B₀)) ^ 2) * (q * c * B₀ * R)) :
    ∃ (e : ℝ → Space) (b : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧
      (∀ t, ‖e t‖ = E₀) ∧ ‖b‖ = B₀ ∧
      IsMotion q c 0 (fun _ t => e t) (fun _ _ => b) (fun _ => 0) x p v 0 T ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ kineticEnergy c 0 (p 0) (v 0) = W₀ ∧
      (∀ t ∈ Icc 0 T, kineticEnergy c 0 (p t) (v t) - W₀ = q * E₀ * c * t) ∧
      kineticEnergy c 0 (p T) (v T) = √(1 + (E₀ / (c * B₀)) ^ 2) * (q * c * B₀ * R) := by
  obtain ⟨β, hβdef⟩ : ∃ β, β = E₀ / (c * B₀) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hE₀ : E₀ = β * (c * B₀) := by rw [hβdef]; field_simp
  rw [← hβdef] at hW' ⊢
  obtain ⟨S, hSdef⟩ : ∃ S, S = √(1 + β ^ 2) := ⟨_, rfl⟩
  rw [← hSdef] at hW' ⊢
  have hS : 0 < S := by rw [hSdef]; positivity
  have h1 : ‖(EuclideanSpace.single 0 1 : Space)‖ = 1 := by simp
  have h2 : ‖(EuclideanSpace.single 1 1 : Space)‖ = 1 := by simp
  have h12 : ⟪(EuclideanSpace.single 0 1 : Space), EuclideanSpace.single 1 1⟫ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  generalize (EuclideanSpace.single 0 1 : Space) = e₁ at h1 h12
  generalize (EuclideanSpace.single 1 1 : Space) = e₂ at h2 h12
  let ρ : ℝ → ℝ := fun t => W₀ / c + q * E₀ * t
  let n : ℝ → ℂ := fun t => Complex.exp (((Real.log (ρ t) / β : ℝ) : ℂ) * Complex.I)
  let T : ℝ := (S * (q * c * B₀ * R) - W₀) / (q * E₀ * c)
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.2 hW') (by positivity)
  have hn : ∀ t, ‖n t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hρ : ∀ t ∈ Icc 0 T, 0 < ρ t := fun t ht => by
    have h3 : 0 ≤ q * E₀ * t := mul_nonneg (by positivity) ht.1
    have h4 : 0 < W₀ / c := by positivity
    exact add_pos_of_pos_of_nonneg h4 h3
  have hρc : ∀ t, ρ t * c = W₀ + q * E₀ * c * t := fun t => by
    simp only [ρ]
    field_simp
  have hρT : ρ T * c = S * (q * c * B₀ * R) := by
    rw [hρc]
    simp only [T]
    field_simp
    ring
  have hdn : ∀ t ∈ Icc 0 T,
      HasDerivAt n (((q * E₀ / ρ t / β : ℝ) : ℂ) * Complex.I * n t) t := fun t ht =>
    hasDerivAt_direction (hρ t ht)
  have hncont : ContinuousOn n (Icc 0 T) := fun t ht => (hdn t ht).continuousAt.continuousWithinAt
  have hnP : ∀ t ∈ Icc 0 T, ‖(ρ t : ℂ) * n t‖ = ρ t := fun t ht => by
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ t ht).le]
  have hdP : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (ρ s : ℂ) * n s)
      (q * ((E₀ : ℂ) * n t + B₀ * (Complex.I * (c * n t)))) t := fun t ht => by
    have h3 : HasDerivAt ρ (q * E₀) t := by
      simpa [ρ] using ((hasDerivAt_id t).const_mul (q * E₀)).const_add (W₀ / c)
    refine (h3.ofReal_comp.mul (hdn t ht)).congr_deriv ?_
    have h4 : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ t ht).ne'
    have h5 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    rw [hE₀]
    push_cast
    field_simp
  have hz : (β : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hzn : ‖(β : ℂ) + Complex.I‖ = S := by
    have h3 := Complex.norm_add_mul_I β 1
    rw [Complex.ofReal_one, one_mul] at h3
    rw [h3, hSdef]
    congr 1
    ring
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hB' : (B₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB.ne'
  have hdX : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => (ρ s : ℂ) * n s / (q * B₀ * ((β : ℂ) + Complex.I))) (c * n t) t :=
    fun t ht => by
    refine ((hdP t ht).div_const _).congr_deriv ?_
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hq' hB') hz), hE₀]
    push_cast
    ring
  have hen : ∀ z, ‖embed e₁ e₂ z‖ = ‖z‖ := norm_embed h1 h2 h12
  have hkin : ∀ t ∈ Icc 0 T, ∀ v,
      kineticEnergy c 0 (embed e₁ e₂ ((ρ t : ℂ) * n t)) v = W₀ + q * E₀ * c * t := by
    intro t ht v
    rw [kineticEnergy, ite_eq_left rfl, hen, hnP t ht, hρc]
  refine ⟨fun t => embed e₁ e₂ (E₀ * n t), -(B₀ • cross e₁ e₂),
    fun t => embed e₁ e₂ ((ρ t : ℂ) * n t / (q * B₀ * ((β : ℂ) + Complex.I))),
    fun t => embed e₁ e₂ ((ρ t : ℂ) * n t), fun t => embed e₁ e₂ (c * n t), T, hT, fun t => ?_, ?_,
    ?_, fun t ht => ?_, ?_, fun t ht => ?_, ?_⟩
  · rw [hen, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hE.le]
  · rw [norm_neg, norm_smul, norm_cross_frame h1 h2 h12, mul_one, Real.norm_of_nonneg hB.le]
  · refine isMotion_of_plane h1 h2 h12 hT (fun t ht => ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩)
      (ac_of_hasDerivAt hT hdX (continuousOn_const.mul hncont))
      (ac_of_hasDerivAt hT hdP ?_) (Eventually.of_forall hdX) (Eventually.of_forall hdP)
    · refine ⟨?_, fun _ => ?_⟩
      · rw [hen, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
      · rw [hen, hnP t ht, ← embed_real_mul]
        congr 1
        have h4 : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ t ht).ne'
        push_cast
        field_simp
    · exact continuousOn_const.mul ((continuousOn_const.mul hncont).add
        (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul hncont))))
  · have h3 : ρ t * c ≤ ρ T * c := by
      rw [hρc, hρc]
      have : q * E₀ * c * t ≤ q * E₀ * c * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      linarith
    rw [hρT] at h3
    rw [hen, norm_div, hnP t ht, norm_mul, norm_mul, hzn, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hq.le, Real.norm_of_nonneg hB.le, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) hc
    ring
  · rw [hkin 0 ⟨le_rfl, hT⟩, mul_zero, add_zero]
  · rw [hkin t ht, add_sub_cancel_left]
  · rw [hkin T ⟨hT, le_rfl⟩, ← hρc, hρT]

end HillasLimit
