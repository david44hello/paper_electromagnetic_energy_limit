-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.LastPart
public import HillasLimit.Proofs.Calculus

/-!
# Theorem 2.4, steps 5 and 6: the whole path

Units with `q = c = B = R = 1`, rest mass zero, the plane as complex numbers.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology

/-- A flight in the plane, numbered by a parameter `s` in `[a, b]`. `X` is the position, `P` the
momentum, `r` the length of path per `s`, `ε` the electric field, at most `β` in size. The magnetic
field turns the particle to the left. Off a countable set `X' = r n` and `P' = r (ε + i n)` with the
direction of flight `n = P / |P|`. -/
structure IsFlight (β : ℝ) (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  position_continuous : ContinuousOn X (Icc a b)
  momentum_continuous : ContinuousOn P (Icc a b)
  momentum_ne : ∀ s ∈ Icc a b, P s ≠ 0
  field_measurable : Measurable ε
  field_le : ∀ s, ‖ε s‖ ≤ β
  speed_measurable : Measurable r
  speed_bounds : ∃ k M : ℝ, 0 < k ∧ ∀ s, k ≤ r s ∧ r s ≤ M
  equations : ∃ C : Set ℝ, C.Countable ∧ ∀ s ∈ Ioo a b \ C,
    HasDerivAt X (r s * (P s / ‖P s‖)) s ∧
      HasDerivAt P (r s * (ε s + Complex.I * (P s / ‖P s‖))) s

private lemma continuousOn_if_le {E : Type*} [TopologicalSpace E] {a b d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b d)) (hfg : f b = g b) :
    ContinuousOn (fun s => if s ≤ b then f s else g s) (Icc a d) := by
  have hunion : Icc a d = Icc a b ∪ Icc b d := (Icc_union_Icc_eq_Icc hab hbd).symm
  rw [hunion]
  have hf' : ContinuousOn (fun s => if s ≤ b then f s else g s) (Icc a b) := by
    refine hf.congr fun s hs => ?_
    exact if_pos hs.2
  have hg' : ContinuousOn (fun s => if s ≤ b then f s else g s) (Icc b d) := by
    refine hg.congr fun s hs => ?_
    by_cases hsb : s = b
    · subst hsb; simp [hfg]
    · have : ¬ s ≤ b := fun h => hsb (le_antisymm h hs.1)
      exact if_neg this
  exact hf'.union_of_isClosed hg' isClosed_Icc isClosed_Icc

/-- Two flights that fit together make one flight. -/
theorem IsFlight.trans {β a b d : ℝ} {X₁ P₁ ε₁ X₂ P₂ ε₂ : ℝ → ℂ} {r₁ r₂ : ℝ → ℝ}
    (h₁ : IsFlight β X₁ P₁ ε₁ r₁ a b) (h₂ : IsFlight β X₂ P₂ ε₂ r₂ b d)
    (hX : X₁ b = X₂ b) (hP : P₁ b = P₂ b) :
    IsFlight β (fun s => if s ≤ b then X₁ s else X₂ s) (fun s => if s ≤ b then P₁ s else P₂ s)
      (fun s => if s ≤ b then ε₁ s else ε₂ s) (fun s => if s ≤ b then r₁ s else r₂ s) a d := by
  obtain ⟨k₁, M₁, hk₁, hb₁⟩ := h₁.speed_bounds
  obtain ⟨k₂, M₂, hk₂, hb₂⟩ := h₂.speed_bounds
  obtain ⟨C₁, hC₁, heq₁⟩ := h₁.equations
  obtain ⟨C₂, hC₂, heq₂⟩ := h₂.equations
  refine
    { le := h₁.le.trans h₂.le
      position_continuous :=
        continuousOn_if_le h₁.le h₂.le h₁.position_continuous h₂.position_continuous hX
      momentum_continuous :=
        continuousOn_if_le h₁.le h₂.le h₁.momentum_continuous h₂.momentum_continuous hP
      momentum_ne := fun s hs => by
        by_cases hsb : s ≤ b
        · simp only [if_pos hsb]
          exact h₁.momentum_ne s ⟨hs.1, hsb⟩
        · simp only [if_neg hsb]
          exact h₂.momentum_ne s ⟨le_of_not_ge hsb, hs.2⟩
      field_measurable := Measurable.ite measurableSet_Iic h₁.field_measurable h₂.field_measurable
      field_le := fun s => by
        by_cases hsb : s ≤ b
        · simp only [if_pos hsb]; exact h₁.field_le s
        · simp only [if_neg hsb]; exact h₂.field_le s
      speed_measurable := Measurable.ite measurableSet_Iic h₁.speed_measurable h₂.speed_measurable
      speed_bounds := ⟨min k₁ k₂, max M₁ M₂, lt_min hk₁ hk₂, fun s => by
        by_cases hsb : s ≤ b
        · simp only [if_pos hsb]
          exact ⟨(min_le_left _ _).trans (hb₁ s).1, (hb₁ s).2.trans (le_max_left _ _)⟩
        · simp only [if_neg hsb]
          exact ⟨(min_le_right _ _).trans (hb₂ s).1, (hb₂ s).2.trans (le_max_right _ _)⟩⟩
      equations := ⟨(C₁ ∪ C₂) ∪ {b}, ((hC₁.union hC₂).union ( countable_singleton b)), ?_⟩ }
  intro s hs
  rcases hs with ⟨⟨has, hsd⟩, hsC⟩
  have hsb_ne : s ≠ b := fun h => hsC (Or.inr (mem_singleton_iff.mpr h))
  have hsC₁ : s ∉ C₁ := fun h => hsC (Or.inl (Or.inl h))
  have hsC₂ : s ∉ C₂ := fun h => hsC (Or.inl (Or.inr h))
  rcases lt_or_gt_of_ne hsb_ne with hsb | hbs
  · have hle : s ≤ b := le_of_lt hsb
    have hevX : (fun t => if t ≤ b then X₁ t else X₂ t) =ᶠ[𝓝 s] X₁ := by
      filter_upwards [gt_mem_nhds hsb] with t ht
      exact if_pos (le_of_lt ht)
    have hevP : (fun t => if t ≤ b then P₁ t else P₂ t) =ᶠ[𝓝 s] P₁ := by
      filter_upwards [gt_mem_nhds hsb] with t ht
      exact if_pos (le_of_lt ht)
    obtain ⟨hdX₁, hdP₁⟩ := heq₁ s ⟨⟨has, hsb⟩, hsC₁⟩
    simp only [if_pos hle]
    exact ⟨hdX₁.congr_of_eventuallyEq hevX, hdP₁.congr_of_eventuallyEq hevP⟩
  · have hnle : ¬ s ≤ b := not_le.mpr hbs
    have hevX : (fun t => if t ≤ b then X₁ t else X₂ t) =ᶠ[𝓝 s] X₂ := by
      filter_upwards [lt_mem_nhds hbs] with t ht
      exact if_neg (not_le.mpr ht)
    have hevP : (fun t => if t ≤ b then P₁ t else P₂ t) =ᶠ[𝓝 s] P₂ := by
      filter_upwards [lt_mem_nhds hbs] with t ht
      exact if_neg (not_le.mpr ht)
    obtain ⟨hdX₂, hdP₂⟩ := heq₂ s ⟨⟨hbs, hsd⟩, hsC₂⟩
    simp only [if_neg hnle]
    exact ⟨hdX₂.congr_of_eventuallyEq hevX, hdP₂.congr_of_eventuallyEq hevP⟩

private lemma one_add_le_limitConstant {β : ℝ} (hβ : 0 < β) :
    1 + β ≤ limitConstant β := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile zero_lt_one hβ
  have hK : limitConstant β = 2 / G ψT := hG.massConstant_eq zero_lt_one hβ
  have hψT_pos : 0 < ψT := by linarith [Real.pi_pos, hG.half_pi_lt]
  have hψT_mem : ψT ∈ Icc 0 Real.pi := ⟨le_of_lt hψT_pos, le_of_lt hG.lt_pi⟩
  have hG_pos : 0 < G ψT := hG.pos ψT ⟨hψT_pos, le_of_lt hG.lt_pi⟩
  have hG_le : G ψT ≤ (1 - Real.cos ψT) / (1 * (1 + β)) :=
    hG.le_one_sub_cos zero_lt_one hβ hψT_mem
  have hcos : 1 - Real.cos ψT ≤ 2 := by linarith [Real.neg_one_le_cos ψT]
  have h1β : 0 < 1 + β := by linarith
  have hG_le' : G ψT ≤ 2 / (1 + β) := by
    have : (1 - Real.cos ψT) / (1 * (1 + β)) ≤ 2 / (1 + β) := by
      rw [one_mul]
      exact div_le_div_of_nonneg_right hcos (le_of_lt h1β)
    exact hG_le.trans this
  rw [hK, le_div_iff₀ hG_pos]
  calc (1 + β) * G ψT ≤ (1 + β) * (2 / (1 + β)) :=
        mul_le_mul_of_nonneg_left hG_le' (le_of_lt h1β)
    _ = 2 := mul_div_cancel₀ 2 (ne_of_gt h1β)

private lemma endAngle_one_pos {β : ℝ} (hβ : 0 < β) : 0 < endAngle 1 β := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile zero_lt_one hβ
  rw [hG.endAngle_eq zero_lt_one hβ]
  linarith [Real.pi_pos, hG.half_pi_lt]

/-- The last part, from the point where the energy is `w ψ₀`. -/
theorem exists_flight_last {β : ℝ} (hβ : 0 < β) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ W₀ < 1 + β ∧
      (∀ p, W₀ ≤ p → p < 1 → ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (a b : ℝ),
        IsFlight β X P ε r a b ∧ (∀ s ∈ Icc a b, ‖X s - 1‖ ≤ 1) ∧ ‖P a‖ = p ∧
        P b = limitConstant β * flightDir (endAngle 1 β)) ∧
      ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (b : ℝ),
        IsFlight β X P ε r 0 b ∧ (∀ s ∈ Icc 0 b, ‖X s - 1‖ ≤ 1) ∧ X 0 = 0 ∧
        P 0 = -Complex.I * W₀ ∧ P b = limitConstant β * flightDir (endAngle 1 β) := by
  obtain ⟨w, r, X, ε, hw_cont, hw_mono, hw0_pos, hw0_lt, hw_end, hr_cont, hr_pos,
    hX_cont, hX0, hX_ball, hε_cont, hε_le, hX_deriv, hP_deriv⟩ := exists_last_part hβ
  set ψT := endAngle 1 β
  have hψT_pos : 0 < ψT := endAngle_one_pos hβ
  have hψT_nonneg : 0 ≤ ψT := le_of_lt hψT_pos
  let clamp : ℝ → ℝ := fun s => max 0 (min s ψT)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s, clamp s ∈ Icc 0 ψT := fun s =>
    ⟨le_max_left _ _, max_le hψT_nonneg (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 ψT, clamp s = s := fun s hs => by
    simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let r' : ℝ → ℝ := fun s => r (clamp s)
  let ε' : ℝ → ℂ := fun s => ε (clamp s)
  let P : ℝ → ℂ := fun s => (w s : ℂ) * flightDir s
  have hr'_cont : Continuous r' := hr_cont.comp_continuous hclamp_cont hclamp_mem
  have hε'_cont : Continuous ε' := hε_cont.comp_continuous hclamp_cont hclamp_mem
  have hne : (Icc 0 ψT).Nonempty := nonempty_Icc.mpr hψT_nonneg
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn hne hr_cont
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hr_cont
  have hk_pos : 0 < r s_min := hr_pos s_min hs_min_mem
  have hr'_bounds : ∀ s, r s_min ≤ r' s ∧ r' s ≤ r s_max := fun s =>
    ⟨hs_min (hclamp_mem s), hs_max (hclamp_mem s)⟩
  have hw_pos : ∀ s ∈ Icc 0 ψT, 0 < w s := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact hw0_pos
    · exact hw0_pos.trans (hw_mono ⟨le_rfl, hψT_nonneg⟩ hs hpos)
  have hP_cont : ContinuousOn P (Icc 0 ψT) :=
    (Complex.continuous_ofReal.comp_continuousOn hw_cont).mul
      (fun s _ => (flightDir_hasDerivAt s).continuousAt.continuousWithinAt)
  have hP_norm : ∀ s ∈ Icc 0 ψT, ‖P s‖ = w s := fun s hs => by
    simp only [P, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw_pos s hs), norm_flightDir, mul_one]
  have hP_ne : ∀ s ∈ Icc 0 ψT, P s ≠ 0 := fun s hs => by
    rw [← norm_ne_zero_iff, hP_norm s hs]
    exact ne_of_gt (hw_pos s hs)
  have hP_dir : ∀ s ∈ Icc 0 ψT, P s / (‖P s‖ : ℂ) = flightDir s := fun s hs => by
    rw [hP_norm s hs]
    have hne0 : (w s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hw_pos s hs))
    exact mul_div_cancel_left₀ (flightDir s) hne0
  have hflight_sub : ∀ a, a ∈ Icc 0 ψT → IsFlight β X P ε' r' a ψT := fun a ha => by
    have hsub : Icc a ψT ⊆ Icc 0 ψT := Icc_subset_Icc_left ha.1
    refine
      { le := ha.2
        position_continuous := hX_cont.mono hsub
        momentum_continuous := hP_cont.mono hsub
        momentum_ne := fun s hs => hP_ne s (hsub hs)
        field_measurable := hε'_cont.measurable
        field_le := fun s => hε_le (clamp s) (hclamp_mem s)
        speed_measurable := hr'_cont.measurable
        speed_bounds := ⟨r s_min, r s_max, hk_pos, hr'_bounds⟩
        equations := ⟨∅, countable_empty, fun s hs => ?_⟩ }
    have hs_oo : s ∈ Ioo 0 ψT := ⟨lt_of_le_of_lt ha.1 hs.1.1, hs.1.2⟩
    have hs_cc : s ∈ Icc 0 ψT := Ioo_subset_Icc_self hs_oo
    have hr_eq : r' s = r s := by simp only [r', hclamp_eq s hs_cc]
    have hε_eq : ε' s = ε s := by simp only [ε', hclamp_eq s hs_cc]
    rw [hP_dir s hs_cc, hr_eq, hε_eq]
    exact ⟨hX_deriv s hs_oo, hP_deriv s hs_oo⟩
  refine ⟨w 0, hw0_pos, hw0_lt, ?_, ?_⟩
  · intro p hp0 hp1
    have hK : 1 < w ψT := by
      rw [hw_end]
      linarith [one_add_le_limitConstant hβ]
    have hp_mem : p ∈ Icc (w 0) (w ψT) := ⟨hp0, le_of_lt (hp1.trans hK)⟩
    obtain ⟨a, ha_mem, hwa⟩ := intermediate_value_Icc hψT_nonneg hw_cont hp_mem
    refine ⟨X, P, ε', r', a, ψT, hflight_sub a ha_mem,
      fun s hs => hX_ball s (Icc_subset_Icc_left ha_mem.1 hs), ?_, ?_⟩
    · rw [hP_norm a ha_mem, hwa]
    · simp only [P, hw_end]
  · refine ⟨X, P, ε', r', ψT, hflight_sub 0 ⟨le_rfl, hψT_nonneg⟩, hX_ball, hX0, ?_, ?_⟩
    · have hfd0 : flightDir 0 = -Complex.I := by
        apply Complex.ext
        · simp [flightDir]
        · simp [flightDir]
      simp only [P, hfd0]
      ring
    · simp only [P, hw_end]

end HillasLimit
