-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Spiral

/-!
# Theorem 2.4, steps 5 and 6: the whole path
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology

/-- Two flights near the point `1` that fit together make one flight near the point `1`. -/
private lemma exists_join {β M a b d : ℝ} {X₁ P₁ ε₁ X₂ P₂ ε₂ : ℝ → ℂ} {r₁ r₂ : ℝ → ℝ}
    (h₁ : IsFlight β X₁ P₁ ε₁ r₁ a b) (h₂ : IsFlight β X₂ P₂ ε₂ r₂ b d)
    (hX : X₁ b = X₂ b) (hP : P₁ b = P₂ b)
    (hb₁ : ∀ s ∈ Icc a b, ‖X₁ s - 1‖ ≤ M) (hb₂ : ∀ s ∈ Icc b d, ‖X₂ s - 1‖ ≤ M) :
    ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ), IsFlight β X P ε r a d ∧ (∀ s ∈ Icc a d, ‖X s - 1‖ ≤ M) ∧
      P a = P₁ a ∧ X d = X₂ d ∧ P d = P₂ d := by
  refine ⟨_, _, _, _, h₁.trans h₂ hX hP, fun s hs => ?_, ite_eq_left h₁.le, ?_, ?_⟩
  · by_cases hsb : s ≤ b
    · simp only [ite_eq_left hsb]
      exact hb₁ s ⟨hs.1, hsb⟩
    · simp only [ite_eq_right hsb]
      exact hb₂ s ⟨le_of_not_ge hsb, hs.2⟩
  · by_cases hdb : d ≤ b
    · have hd : d = b := le_antisymm hdb h₂.le
      simp only [ite_eq_left hdb]
      rw [hd, hX]
    · simp only [ite_eq_right hdb]
  · by_cases hdb : d ≤ b
    · have hd : d = b := le_antisymm hdb h₂.le
      simp only [ite_eq_left hdb]
      rw [hd, hP]
    · simp only [ite_eq_right hdb]

/-- The whole path: from any momentum `p < 1` to the momentum `K(β)`, in a ball of radius `1 + δ`. -/
theorem exists_flight {β δ p : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hp : 0 < p) (hp' : p < 1) :
    ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (a b : ℝ), IsFlight β X P ε r a b ∧
      (∀ s ∈ Icc a b, ‖X s - 1‖ ≤ 1 + δ) ∧ ‖P a‖ = p ∧
      P b = limitConstant β * flightDir (endAngle 1 β) := by
  obtain ⟨W₀, hW₀, hW₀', hbig, X₂, P₂, ε₂, r₂, b, h₂, hball₂, hX₂, hP₂, hend⟩ :=
    exists_flight_last hβ
  rcases le_or_gt W₀ p with hpW | hpW
  · obtain ⟨X, P, ε, r, a, b, h, hball, ha, hb⟩ := hbig p hpW hp'
    exact ⟨X, P, ε, r, a, b, h, fun s hs => (hball s hs).trans (by linarith), ha, hb⟩
  have hδ' : 0 < min δ β := lt_min hδ hβ
  have hδδ : min δ β ≤ δ := min_le_left _ _
  have hball₂' : ∀ s ∈ Icc 0 b, ‖X₂ s - 1‖ ≤ 1 + δ := fun s hs =>
    (hball₂ s hs).trans (by linarith)
  rcases le_or_gt W₀ 1 with hW1 | hW1
  · obtain ⟨X₁, P₁, ε₁, r₁, a, h₁, hX₁, hP₁, ha, hball₁⟩ :=
      exists_spiral (β := β) (z := 0) (d := -Complex.I) hδ' (min_le_right _ _) hp hpW.le
        (by simp) 0
    have hball₁' : ∀ s ∈ Icc a 0, ‖X₁ s - 1‖ ≤ 1 + δ := by
      intro s hs
      have hc : X₁ s - (0 + Complex.I * W₀ * -Complex.I) = X₁ s - W₀ := by
        linear_combination (W₀ : ℂ) * Complex.I_mul_I
      have h3 := hball₁ s hs
      rw [hc] at h3
      have h4 : ‖(W₀ : ℂ) - 1‖ = 1 - W₀ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        ring
      have h5 : ‖X₁ s - 1‖ ≤ ‖X₁ s - W₀‖ + ‖(W₀ : ℂ) - 1‖ := by
        have h6 : X₁ s - 1 = (X₁ s - W₀) + ((W₀ : ℂ) - 1) := by ring
        rw [h6]
        exact norm_add_le _ _
      have h7 : W₀ * min δ β ≤ 1 * δ := mul_le_mul hW1 hδδ hδ'.le zero_le_one
      rw [h4] at h5
      linarith
    obtain ⟨X, P, ε, r, h, hball, hPa, -, hPb⟩ :=
      exists_join h₁ h₂ (by rw [hX₁, hX₂]) (by rw [hP₁, hP₂]; ring) hball₁' hball₂'
    exact ⟨X, P, ε, r, a, b, h, hball, by rw [hPa, ha], by rw [hPb, hend]⟩
  · obtain ⟨X₁, P₁, ε₁, r₁, a₁, h₁, hX₁, hP₁, hball₁, d, hd, hPa₁, hXa₁⟩ :=
      exists_wall hβ hW1.le hW₀' 0
    obtain ⟨X₀, P₀, ε₀, r₀, a, h₀, hX₀, hP₀, ha, hball₀⟩ :=
      exists_spiral (β := β) (z := X₁ a₁) (d := d) hδ' (min_le_right _ _) hp hp'.le hd a₁
    have hball₀' : ∀ s ∈ Icc a a₁, ‖X₀ s - 1‖ ≤ 1 + δ := by
      intro s hs
      have h3 := hball₀ s hs
      rw [Complex.ofReal_one, mul_one, hXa₁] at h3
      linarith
    obtain ⟨X₃, P₃, ε₃, r₃, h₃, hball₃, hPa₃, hX₃, hP₃⟩ :=
      exists_join h₀ h₁ hX₀ (by rw [hP₀, hPa₁, Complex.ofReal_one, one_mul]) hball₀'
        (fun s hs => (hball₁ s hs).le.trans (by linarith))
    obtain ⟨X, P, ε, r, h, hball, hPa, -, hPb⟩ :=
      exists_join h₃ h₂ (by rw [hX₃, hX₁, hX₂]) (by rw [hP₃, hP₁, hP₂]) hball₃ hball₂'
    exact ⟨X, P, ε, r, a, b, h, hball, by rw [hPa, hPa₃, ha], by rw [hPb, hend]⟩

end HillasLimit
