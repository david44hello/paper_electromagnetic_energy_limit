-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Defs.Main

/-!
# The function `S`
-/

@[expose] public section

namespace HillasLimit

open Set

private theorem slope_middle {β y : ℝ} (hβ : 0 < β) (h0 : 0 ≤ y) (h1 : y ≤ 1 / β) :
    slope β y = (1 - β ^ 2 * y ^ 2) / (1 + β * √(1 + y ^ 2 - β ^ 2 * y ^ 2)) := by
  unfold slope
  split_ifs with h h'
  · have : y = 0 := le_antisymm h h0
    subst this
    simp
  · have : y = 1 / β := le_antisymm h1 h'
    subst this
    field_simp
    simp
  · rfl

private theorem slope_data {β y : ℝ} (hβ : 0 < β) (h0 : 0 ≤ y) (h1 : y ≤ 1 / β) :
    ∃ r : ℝ, r = √(1 + y ^ 2 - β ^ 2 * y ^ 2) ∧ 0 < r ∧ r ^ 2 = 1 + y ^ 2 - β ^ 2 * y ^ 2 ∧
      slope β y = (1 - β ^ 2 * y ^ 2) / (1 + β * r) ∧ β * y ≤ 1 := by
  have hby : β * y ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hβ.le
    rwa [mul_one_div_cancel hβ.ne'] at this
  have hsq : β ^ 2 * y ^ 2 ≤ 1 := by
    have h3 : (β * y) ^ 2 ≤ 1 := by
      have : 0 ≤ β * y := by positivity
      nlinarith
    nlinarith [h3]
  have hpos : 0 < 1 + y ^ 2 - β ^ 2 * y ^ 2 := by
    rcases h0.eq_or_lt with h | h
    · subst h
      norm_num
    · have : 0 < y ^ 2 := by positivity
      linarith
  exact ⟨_, rfl, Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le, slope_middle hβ h0 h1, hby⟩

/-- The defining equation of `S` on `[0, 1/β]`. -/
theorem slope_equation {β y : ℝ} (hβ : 0 < β) (h0 : 0 ≤ y) (h1 : y ≤ 1 / β) :
    slope β y + β * √(slope β y ^ 2 + y ^ 2) = 1 := by
  obtain ⟨r, -, hr, hr2, hS, -⟩ := slope_data hβ h0 h1
  have hd : 0 < 1 + β * r := by positivity
  have hN : √(slope β y ^ 2 + y ^ 2) = (r + β * y ^ 2) / (1 + β * r) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hS]
    field_simp
    linear_combination (-(1 - β ^ 2 * y ^ 2)) * hr2
  rw [hN, hS]
  field_simp
  nlinarith [hr2]

theorem slope_nonneg {β : ℝ} (hβ : 0 < β) (y : ℝ) : 0 ≤ slope β y := by
  rcases le_total y 0 with h | h
  · simp only [slope, if_pos h]
    positivity
  rcases le_total y (1 / β) with h' | h'
  · obtain ⟨r, -, hr, -, hS, hby⟩ := slope_data hβ h h'
    rw [hS]
    have : (β * y) ^ 2 ≤ 1 := by
      have : 0 ≤ β * y := by positivity
      nlinarith
    exact div_nonneg (by nlinarith) (by positivity)
  · have h0 : ¬ y ≤ 0 := by
      have : 0 < 1 / β := by positivity
      linarith
    simp only [slope, if_neg h0, if_pos h', le_refl]

theorem slope_eq_zero {β y : ℝ} (hβ : 0 < β) (hy : 1 / β ≤ y) : slope β y = 0 := by
  have h0 : ¬ y ≤ 0 := by
    have : 0 < 1 / β := by positivity
    linarith
  simp only [slope, if_neg h0, if_pos hy]

theorem slope_le {β : ℝ} (hβ : 0 < β) (y : ℝ) : slope β y ≤ 1 / (1 + β) := by
  rcases le_total y 0 with h | h
  · simp only [slope, if_pos h, le_refl]
  rcases le_total y (1 / β) with h' | h'
  · have h1 := slope_equation hβ h h'
    have h2 : slope β y ≤ √(slope β y ^ 2 + y ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]
  · rw [slope_eq_zero hβ h']
    positivity

theorem slope_pos {β y : ℝ} (hβ : 0 < β) (hy : y < 1 / β) : 0 < slope β y := by
  rcases le_total y 0 with h | h
  · simp only [slope, if_pos h]
    positivity
  · obtain ⟨r, -, hr, -, hS, -⟩ := slope_data hβ h hy.le
    rw [hS]
    have hby : β * y < 1 := by
      have := mul_lt_mul_of_pos_left hy hβ
      rwa [mul_one_div_cancel hβ.ne'] at this
    have : 0 ≤ β * y := by positivity
    have : (β * y) ^ 2 < 1 := by nlinarith
    exact div_pos (by nlinarith) (by positivity)

/-- Every `s ≥ 0` with `s + β √(s² + y²) ≤ 1` is at most `S(y)`. -/
theorem le_slope {β s y : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (hy : 0 ≤ y)
    (h : s + β * √(s ^ 2 + y ^ 2) ≤ 1) : s ≤ slope β y := by
  have h1 : y ≤ √(s ^ 2 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have h2 : y ≤ 1 / β := by
    rw [le_div_iff₀ hβ]
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  by_contra hlt
  push Not at hlt
  have h3 := slope_equation hβ hy h2
  have h4 : √(slope β y ^ 2 + y ^ 2) ≤ √(s ^ 2 + y ^ 2) := by
    apply Real.sqrt_le_sqrt
    have := slope_nonneg hβ y
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hβ.le]

theorem slope_antitone {β : ℝ} (hβ : 0 < β) : Antitone (slope β) := by
  intro y z hyz
  rcases le_total y 0 with h | h
  · have : slope β y = 1 / (1 + β) := by simp only [slope, if_pos h]
    rw [this]
    exact slope_le hβ z
  rcases le_total (1 / β) z with h' | h'
  · rw [slope_eq_zero hβ h']
    exact slope_nonneg hβ y
  · refine le_slope hβ (slope_nonneg hβ z) h ?_
    rw [← slope_equation hβ (h.trans hyz) h']
    gcongr

private theorem slope_sub_le {β y z : ℝ} (hβ : 0 < β) (h0 : 0 ≤ y) (hyz : y ≤ z) (h1 : z ≤ 1 / β) :
    slope β y - slope β z ≤ β * (z - y) := by
  have hy := slope_equation hβ h0 (hyz.trans h1)
  have hz := slope_equation hβ (h0.trans hyz) h1
  have hanti := slope_antitone hβ hyz
  have h3 : √(slope β z ^ 2 + z ^ 2) ≤ √(slope β y ^ 2 + y ^ 2) + (z - y) := by
    rw [Real.sqrt_le_left (by positivity [sub_nonneg.2 hyz])]
    have h4 : y ≤ √(slope β y ^ 2 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (slope β y)])
    have h5 := Real.sq_sqrt (show 0 ≤ slope β y ^ 2 + y ^ 2 by positivity)
    have h6 := slope_nonneg hβ z
    nlinarith [mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h4)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ.le]

private theorem slope_clamp {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    slope β y = slope β (max 0 (min y (1 / β))) := by
  have hb : 0 < 1 / β := by positivity
  rcases le_total y 0 with h | h
  · have : max 0 (min y (1 / β)) = 0 := max_eq_left ((min_le_left _ _).trans h)
    rw [this]
    simp [slope, h]
  rcases le_total y (1 / β) with h' | h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h', max_eq_right hb.le, slope_eq_zero hβ h', slope_eq_zero hβ le_rfl]

/-- The slope of `S` is at most `β` in size. -/
theorem slope_lipschitz {β : ℝ} (hβ : 0 < β) : LipschitzWith (Real.toNNReal β) (slope β) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  wlog hyz : y ≤ z generalizing y z
  · rw [dist_comm, dist_comm y z]
    exact this z y (le_of_not_ge hyz)
  have hb : 0 < 1 / β := by positivity
  rw [Real.coe_toNNReal _ hβ.le, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.2 (slope_antitone hβ hyz)), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hyz), slope_clamp hβ y, slope_clamp hβ z]
  have hm : max 0 (min y (1 / β)) ≤ max 0 (min z (1 / β)) :=
    max_le_max le_rfl (min_le_min hyz le_rfl)
  refine (slope_sub_le hβ (le_max_left _ _) hm (max_le hb.le (min_le_right _ _))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hβ.le
  have h1 := abs_max_sub_max_le_abs (min z (1 / β)) (min y (1 / β)) 0
  have h2 := abs_min_sub_min_le_max z (1 / β) y (1 / β)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (sub_nonneg.2 hyz)] at h2
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h1
  exact (le_abs_self _).trans (h1.trans h2)

/-- `S` falls when `β` grows and `y` stays. -/
theorem slope_anti_param {β₁ β₂ y : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (hy : 0 ≤ y) :
    slope β₂ y ≤ slope β₁ y := by
  have h2 : 0 < β₂ := h1.trans_le h12
  rcases le_total (1 / β₂) y with h | h
  · rw [slope_eq_zero h2 h]
    exact slope_nonneg h1 y
  · refine le_slope h1 (slope_nonneg h2 y) hy ?_
    rw [← slope_equation h2 hy h]
    gcongr

/-- `β S(z/β)` does not fall when `β` grows and `z` stays. -/
theorem mul_slope_mono_param {β₁ β₂ z : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (hz : 0 ≤ z) :
    β₁ * slope β₁ (z / β₁) ≤ β₂ * slope β₂ (z / β₂) := by
  have h2 : 0 < β₂ := h1.trans_le h12
  rcases le_total 1 z with h | h
  · rw [slope_eq_zero h1 (by gcongr), mul_zero]
    exact mul_nonneg h2.le (slope_nonneg h2 _)
  · have he := slope_equation h1 (show 0 ≤ z / β₁ by positivity) (by gcongr)
    have hs := slope_nonneg h1 (z / β₁)
    set s := slope β₁ (z / β₁) with hsdef
    have hr : ∀ b : ℝ, 0 < b → b * √((β₁ * s / b) ^ 2 + (z / b) ^ 2) = √((β₁ * s) ^ 2 + z ^ 2) := by
      intro b hb
      rw [← Real.sqrt_sq hb.le, ← Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
      congr 1
      field_simp
    have e1 := hr β₁ h1
    rw [mul_div_cancel_left₀ _ h1.ne'] at e1
    have h3 : β₁ * s / β₂ ≤ slope β₂ (z / β₂) := by
      refine le_slope h2 (by positivity) (by positivity) ?_
      rw [hr β₂ h2, ← e1]
      have : β₁ * s / β₂ ≤ s := by
        rw [div_le_iff₀ h2]
        nlinarith
      linarith
    rwa [div_le_iff₀' h2] at h3

/-- The inequality (2.7) of the paper in the form that the weight needs: `u y + (w + 1) S(y) ≤ 1`
if `u² + w² ≤ β²`. -/
theorem key_le_one {β y u w : ℝ} (hβ : 0 < β) (h0 : 0 ≤ y) (h1 : y ≤ 1 / β)
    (huw : u ^ 2 + w ^ 2 ≤ β ^ 2) : u * y + (w + 1) * slope β y ≤ 1 := by
  have he := slope_equation hβ h0 h1
  set s := slope β y
  have h2 : u * y + w * s ≤ β * √(s ^ 2 + y ^ 2) := by
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u * s - w * y), sq_nonneg s, sq_nonneg y,
      mul_le_mul_of_nonneg_right huw (show 0 ≤ s ^ 2 + y ^ 2 by positivity)]
  linarith

/-- For `0 ≤ a ≤ π/2` and `y = cos a / (β + sin a)`, `S = sin a / (β + sin a)`. -/
theorem slope_of_angle' {β a : ℝ} (hβ : 0 < β) (ha : a ∈ Icc 0 (Real.pi / 2)) :
    slope β (Real.cos a / (β + Real.sin a)) = Real.sin a / (β + Real.sin a) := by
  have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hd : 0 < β + Real.sin a := by linarith
  have hy : 0 ≤ Real.cos a / (β + Real.sin a) := by positivity
  have h1 : Real.sin a / (β + Real.sin a) +
      β * √((Real.sin a / (β + Real.sin a)) ^ 2 + (Real.cos a / (β + Real.sin a)) ^ 2) = 1 := by
    have : (Real.sin a / (β + Real.sin a)) ^ 2 + (Real.cos a / (β + Real.sin a)) ^ 2 =
        (1 / (β + Real.sin a)) ^ 2 := by
      field_simp
      linarith [Real.sin_sq_add_cos_sq a]
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  have h2 := le_slope hβ (by positivity) hy h1.le
  have h3 : Real.cos a / (β + Real.sin a) ≤ 1 / β := by
    rw [div_le_div_iff₀ hd hβ]
    nlinarith [Real.cos_le_one a]
  have h4 := slope_equation hβ hy h3
  refine le_antisymm ?_ h2
  by_contra hlt
  push Not at hlt
  have h5 : √((Real.sin a / (β + Real.sin a)) ^ 2 + (Real.cos a / (β + Real.sin a)) ^ 2) ≤
      √(slope β (Real.cos a / (β + Real.sin a)) ^ 2 + (Real.cos a / (β + Real.sin a)) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : 0 ≤ Real.sin a / (β + Real.sin a) := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hβ.le]

/-- The derivative of `S` inside `(0, 1/β)`, equation (2.3) of the paper written with `S` instead of the
angle `a`. -/
theorem slope_hasDerivAt {β y : ℝ} (hβ : 0 < β) (h0 : 0 < y) (h1 : y < 1 / β) :
    HasDerivAt (slope β)
      (-(β ^ 2 * y / (1 - slope β y + β ^ 2 * slope β y))) y := by
  obtain ⟨r, hrdef, hr, hr2, hS, -⟩ := slope_data hβ h0.le h1.le
  have hd : 0 < 1 + β * r := by positivity
  have hpos : 0 < 1 + y ^ 2 - β ^ 2 * y ^ 2 := by rw [← hr2]; positivity
  have e1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2 - β ^ 2 * z ^ 2) (2 * y - β ^ 2 * (2 * y)) y := by
    have h := hasDerivAt_pow 2 y
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact (h.const_add 1).sub (h.const_mul _)
  have e2 : HasDerivAt (fun z : ℝ => 1 - β ^ 2 * z ^ 2) (-(β ^ 2 * (2 * y))) y := by
    have h := hasDerivAt_pow 2 y
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact (h.const_mul _).const_sub 1
  have e3 := ((e1.sqrt hpos.ne').const_mul β).const_add 1
  have e4 := e2.div e3 (by rw [← hrdef]; exact hd.ne')
  have heq : slope β =ᶠ[nhds y]
      fun z => (1 - β ^ 2 * z ^ 2) / (1 + β * √(1 + z ^ 2 - β ^ 2 * z ^ 2)) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with z hz
    exact slope_middle hβ hz.1.le hz.2.le
  refine (e4.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← hrdef]
  have h6 : 1 - slope β y + β ^ 2 * slope β y = β * r := by
    rw [hS]
    field_simp
    linear_combination (-(β ^ 2)) * hr2
  rw [h6]
  field_simp
  linear_combination (-β ^ 2) * hr2

end HillasLimit
