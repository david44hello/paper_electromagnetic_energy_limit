-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Profile

/-!
# The weight for different `θ` and `β`
-/

@[expose] public section

namespace HillasLimit

open Set Filter
open scoped Topology

/-- The right derivative of a weight. -/
theorem IsProfile.hasDerivWithinAt_Ici {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G)
    (hψ : ψ ∈ Ico 0 Real.pi) : HasDerivWithinAt G (rate θ β ψ (G ψ)) (Ici ψ) ψ := by
  refine (hG.deriv ψ (Ico_subset_Icc_self hψ)).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (Ico_mem_nhdsGE hψ.2) fun r hr => ⟨hψ.1.trans hr.1, hr.2.le⟩

theorem IsProfile.continuousOn {θ β ψT : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G) :
    ContinuousOn G (Icc 0 Real.pi) := fun ψ hψ => (hG.deriv ψ hψ).continuousWithinAt

theorem IsProfile.nonneg {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G)
    (hψ : ψ ∈ Icc 0 Real.pi) : 0 ≤ G ψ := by
  rcases hψ.1.eq_or_lt with h | h
  · rw [← h, hG.zero]
  · exact (hG.pos ψ ⟨h, hψ.2⟩).le

theorem IsProfile.end_eq {θ β ψT : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G) :
    G Real.pi = G ψT := hG.const _ ⟨hG.lt_pi.le, le_rfl⟩

theorem IsProfile.massConstant_eq' {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : massConstant θ β = 2 / G Real.pi ∧ 0 < G Real.pi :=
  ⟨by rw [hG.massConstant_eq hθ hβ, hG.end_eq], hG.pos _ ⟨Real.pi_pos, le_rfl⟩⟩

private theorem sin_nonneg_of_mem {ψ : ℝ} (hψ : ψ ∈ Ico 0 Real.pi) : 0 ≤ Real.sin ψ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2.le

/-- Remark (e): `K_θ(β) < K(β)` for `0 < θ < 1`. -/
theorem massConstant_lt' {θ β : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hβ : 0 < β) :
    massConstant θ β < limitConstant β := by
  obtain ⟨ψH, H, hH⟩ := exists_isProfile hθ hβ
  obtain ⟨ψG, G, hG⟩ := exists_isProfile one_pos hβ
  obtain ⟨eH, pH⟩ := hH.massConstant_eq' hθ hβ
  obtain ⟨eG, pG⟩ := hG.massConstant_eq' one_pos hβ
  rw [limitConstant, eH, eG]
  -- the rate for `θ` is at least the rate for `1`
  have rate_le : ∀ ψ ∈ Ico 0 Real.pi, ∀ g, rate 1 β ψ g ≤ rate θ β ψ g := by
    intro ψ hψ g
    unfold rate
    refine mul_le_mul_of_nonneg_right ?_ (sin_nonneg_of_mem hψ)
    rw [div_one, le_div_iff₀ hθ]
    nlinarith [slope_nonneg hβ (g / Real.sin ψ)]
  have hle : ∀ ψ ∈ Icc 0 Real.pi, G ψ ≤ H ψ := by
    intro ψ hψ
    refine hH.comparison hθ hβ hψ.1 hψ.2 (hG.continuousOn.mono (Icc_subset_Icc le_rfl hψ.2))
      hG.zero.le (g' := fun r => rate 1 β r (G r)) (fun r hr => ?_) (fun r hr => ?_)
    · exact hG.hasDerivWithinAt_Ici ⟨hr.1, hr.2.trans_le hψ.2⟩
    · exact rate_le r ⟨hr.1, hr.2.trans_le hψ.2⟩ _
  -- the difference, times `exp (β ψ)`, does not fall
  have dG : ∀ ψ ∈ Ioo 0 Real.pi, HasDerivAt G (rate 1 β ψ (G ψ)) ψ := fun ψ hψ =>
    (hG.deriv ψ (Ioo_subset_Icc_self hψ)).hasDerivAt (Icc_mem_nhds hψ.1 hψ.2)
  have dH : ∀ ψ ∈ Ioo 0 Real.pi, HasDerivAt H (rate θ β ψ (H ψ)) ψ := fun ψ hψ =>
    (hH.deriv ψ (Ioo_subset_Icc_self hψ)).hasDerivAt (Icc_mem_nhds hψ.1 hψ.2)
  have hlip : ∀ ψ ∈ Ioo 0 Real.pi, -(β * (H ψ - G ψ)) ≤ rate 1 β ψ (H ψ) - rate 1 β ψ (G ψ) := by
    intro ψ hψ
    have hs : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
    have h1 := (slope_lipschitz hβ).dist_le_mul (H ψ / Real.sin ψ) (G ψ / Real.sin ψ)
    rw [Real.coe_toNNReal _ hβ.le, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs,
      abs_of_nonneg (sub_nonneg.2 (hle ψ (Ioo_subset_Icc_self hψ)))] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : β * ((H ψ - G ψ) / Real.sin ψ) * Real.sin ψ = β * (H ψ - G ψ) := by field_simp
    unfold rate
    rw [div_one, div_one, ← sub_mul]
    nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]
  have hmono : MonotoneOn (fun ψ => (H ψ - G ψ) * Real.exp (β * ψ)) (Icc 0 Real.pi) := by
    have hd : ∀ ψ ∈ Ioo 0 Real.pi, HasDerivAt (fun ψ => (H ψ - G ψ) * Real.exp (β * ψ))
        ((rate θ β ψ (H ψ) - rate 1 β ψ (G ψ)) * Real.exp (β * ψ) +
          (H ψ - G ψ) * (Real.exp (β * ψ) * (β * 1))) ψ := fun ψ hψ =>
      ((dH ψ hψ).sub (dG ψ hψ)).mul (((hasDerivAt_id ψ).const_mul β).exp)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact (hH.continuousOn.sub hG.continuousOn).mul (by fun_prop)
    · rw [interior_Icc]
      exact fun ψ hψ => (hd ψ hψ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro ψ hψ
      rw [(hd ψ hψ).deriv]
      have h1 := hlip ψ hψ
      have h2 := rate_le ψ ⟨hψ.1.le, hψ.2⟩ (H ψ)
      have h3 := Real.exp_pos (β * ψ)
      nlinarith [mul_nonneg (show 0 ≤ rate θ β ψ (H ψ) - rate 1 β ψ (G ψ) + β * (H ψ - G ψ) by
        linarith) h3.le]
  -- the difference is not zero everywhere
  obtain ⟨r, hr, hlt⟩ : ∃ r ∈ Ioo 0 (Real.pi / 2), G r < H r := by
    by_contra hne
    push Not at hne
    have hhalf : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
    have heq : ∀ r ∈ Ioo 0 (Real.pi / 2), H r = G r := fun r hr =>
      le_antisymm (hne r hr) (hle r ⟨hr.1.le, (hr.2.trans hhalf).le⟩)
    have hq : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hq' : Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨hq.1, hq.2.trans hhalf⟩
    have h1 : HasDerivAt G (rate θ β (Real.pi / 4) (H (Real.pi / 4))) (Real.pi / 4) := by
      refine (dH _ hq').congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr using (heq r hr).symm
    have h2 := h1.unique (dG _ hq')
    rw [heq _ hq] at h2
    have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_mem_Ioo hq'
    have h3 : G (Real.pi / 4) / Real.sin (Real.pi / 4) < 1 / β := by
      have := hG.lt _ ⟨hq.1, hq.2.trans hG.half_pi_lt⟩
      rw [div_lt_iff₀ hs]
      linarith [show 1 / β * Real.sin (Real.pi / 4) = Real.sin (Real.pi / 4) / β by ring]
    have h4 := slope_pos hβ h3
    unfold rate at h2
    have h5 := mul_right_cancel₀ hs.ne' h2
    rw [div_one, div_eq_iff hθ.ne'] at h5
    nlinarith
  have hr' : r ∈ Icc 0 Real.pi := ⟨hr.1.le, by linarith [hr.2, Real.pi_pos]⟩
  have h1 := hmono hr' (right_mem_Icc.2 Real.pi_pos.le) hr'.2
  have h2 : 0 < (H r - G r) * Real.exp (β * r) := mul_pos (sub_pos.2 hlt) (Real.exp_pos _)
  have h3 : 0 < H Real.pi - G Real.pi := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos (β * Real.pi)).le
    simp only at h1
    linarith
  exact div_lt_div_of_pos_left two_pos pG (by linarith)

/-- Step 1 of Proposition 2.5, by comparison of the equations for `G`: `K(β)` does not fall. -/
theorem limitConstant_monotoneOn : MonotoneOn limitConstant (Ioi 0) := by
  intro β₁ h₁ β₂ h₂ h12
  simp only [mem_Ioi] at h₁ h₂
  obtain ⟨ψ₁, G₁, hG₁⟩ := exists_isProfile one_pos h₁
  obtain ⟨ψ₂, G₂, hG₂⟩ := exists_isProfile one_pos h₂
  obtain ⟨e₁, p₁⟩ := hG₁.massConstant_eq' one_pos h₁
  obtain ⟨e₂, p₂⟩ := hG₂.massConstant_eq' one_pos h₂
  rw [limitConstant, limitConstant, e₁, e₂]
  refine div_le_div_of_nonneg_left two_pos.le p₂ ?_
  refine hG₁.comparison one_pos h₁ Real.pi_pos.le le_rfl hG₂.continuousOn hG₂.zero.le
    (g' := fun r => rate 1 β₂ r (G₂ r)) (fun r hr => hG₂.hasDerivWithinAt_Ici hr) (fun r hr => ?_)
  have hs := sin_nonneg_of_mem hr
  unfold rate
  refine mul_le_mul_of_nonneg_right ?_ hs
  rw [div_one, div_one]
  exact slope_anti_param h₁ h12 (div_nonneg (hG₂.nonneg (Ico_subset_Icc_self hr)) hs)

/-- Step 1 of Proposition 2.5, by comparison of the equations for `β G`: `K(β)/β` does not rise. -/
theorem limitConstant_div_antitoneOn : AntitoneOn (fun β => limitConstant β / β) (Ioi 0) := by
  intro β₁ h₁ β₂ h₂ h12
  simp only [mem_Ioi] at h₁ h₂
  obtain ⟨ψ₁, G₁, hG₁⟩ := exists_isProfile one_pos h₁
  obtain ⟨ψ₂, G₂, hG₂⟩ := exists_isProfile one_pos h₂
  obtain ⟨e₁, p₁⟩ := hG₁.massConstant_eq' one_pos h₁
  obtain ⟨e₂, p₂⟩ := hG₂.massConstant_eq' one_pos h₂
  simp only [limitConstant]
  rw [e₁, e₂, div_div, div_div]
  have key : β₁ / β₂ * G₁ Real.pi ≤ G₂ Real.pi := by
    refine hG₂.comparison one_pos h₂ Real.pi_pos.le le_rfl
      (g := fun r => β₁ / β₂ * G₁ r) (continuousOn_const.mul hG₁.continuousOn) (by simp [hG₁.zero])
      (g' := fun r => β₁ / β₂ * rate 1 β₁ r (G₁ r))
      (fun r hr => (hG₁.hasDerivWithinAt_Ici hr).const_mul _) (fun r hr => ?_)
    have hs := sin_nonneg_of_mem hr
    have h1 := mul_slope_mono_param h₁ h12
      (show 0 ≤ β₁ * (G₁ r / Real.sin r) from
        mul_nonneg h₁.le (div_nonneg (hG₁.nonneg (Ico_subset_Icc_self hr)) hs))
    rw [mul_div_cancel_left₀ _ h₁.ne'] at h1
    unfold rate
    rw [div_one, div_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [div_mul_eq_mul_div, div_le_iff₀' h₂]
    refine h1.trans (le_of_eq ?_)
    congr 2
    ring
  refine div_le_div_of_nonneg_left two_pos.le (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ h₂] at key
  linarith

end HillasLimit
