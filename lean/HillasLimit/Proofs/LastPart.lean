-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Profile

/-!
# Theorem 2.4, steps 1 to 4: the last part of the best path

Units with `q = c = B = R = 1`. The path is numbered by the direction of flight
`n(ψ) = (sin ψ, -cos ψ)`, `0 ≤ ψ ≤ ψT`, and the plane is written with complex numbers.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology

/-- The direction of flight `(sin ψ, -cos ψ)`. -/
noncomputable def flightDir (ψ : ℝ) : ℂ := ⟨Real.sin ψ, -Real.cos ψ⟩

theorem flightDir_eq (ψ : ℝ) :
    flightDir ψ = (Real.sin ψ : ℂ) + ((-Real.cos ψ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [flightDir, -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem norm_flightDir (ψ : ℝ) : ‖flightDir ψ‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [flightDir]

theorem flightDir_hasDerivAt (ψ : ℝ) : HasDerivAt flightDir (Complex.I * flightDir ψ) ψ := by
  have h1 := (Real.hasDerivAt_sin ψ).ofReal_comp
  have h2 := ((Real.hasDerivAt_cos ψ).neg.ofReal_comp).mul_const Complex.I
  have h := h1.add h2
  have he : flightDir = fun s : ℝ =>
      (Real.sin s : ℂ) + ((-Real.cos s : ℝ) : ℂ) * Complex.I := funext flightDir_eq
  rw [he]
  convert h using 1
  apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos]

/-- A positive function with a given logarithmic derivative on `[0, b]` and a given value at `b`. -/
theorem exists_energy {b K : ℝ} {l : ℝ → ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (hl : ContinuousOn l (Icc 0 b)) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ ψ, 0 < w ψ) ∧ w b = K ∧
      ∀ ψ ∈ Icc 0 b, HasDerivAt w (l ψ * w ψ) ψ := by
  set L : ℝ → ℝ := IccExtend hb (domRestrict (Icc 0 b) l) with hLdef
  have hL : Continuous L := (continuousOn_iff_continuous_domRestrict.1 hl).Icc_extend'
  have hLl : ∀ ψ ∈ Icc 0 b, L ψ = l ψ := fun ψ hψ => by
    rw [hLdef, IccExtend_of_mem hb _ hψ]; rfl
  have hd : ∀ ψ, HasDerivAt (fun ψ => K * Real.exp (∫ s in b..ψ, L s))
      (L ψ * (K * Real.exp (∫ s in b..ψ, L s))) ψ := fun ψ => by
    have h := ((hL.integral_hasStrictDerivAt b ψ).hasDerivAt.exp).const_mul K
    convert h using 1
    ring
  refine ⟨fun ψ => K * Real.exp (∫ s in b..ψ, L s), ?_, ?_, ?_, ?_⟩
  · exact continuous_iff_continuousAt.2 fun ψ => (hd ψ).continuousAt
  · intro ψ; positivity
  · simp
  · intro ψ hψ
    rw [← hLl ψ hψ]
    exact hd ψ

/-- A function that vanishes at both ends of `[0, b]`, with a derivative `p f` where `p > 0` and `f`
is strictly decreasing, is nowhere negative, and `f` begins with a positive value. -/
theorem nonneg_of_deriv_sign {b : ℝ} {Q f p : ℝ → ℝ} (hb : 0 < b) (hQ : ContinuousOn Q (Icc 0 b))
    (hf : StrictAntiOn f (Icc 0 b)) (hp : ∀ ψ ∈ Ioo 0 b, 0 < p ψ)
    (hd : ∀ ψ ∈ Ioo 0 b, HasDerivAt Q (p ψ * f ψ) ψ) (h0 : Q 0 = 0) (h1 : Q b = 0) :
    0 < f 0 ∧ ∀ ψ ∈ Icc 0 b, 0 ≤ Q ψ := by
  constructor
  · by_contra hneg
    have hlt : StrictAntiOn Q (Icc 0 b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 b) hQ
      intro ψ hψ
      rw [interior_Icc] at hψ
      rw [(hd ψ hψ).deriv]
      have h2 : f ψ < f 0 := hf (left_mem_Icc.2 hb.le) (Ioo_subset_Icc_self hψ) hψ.1
      exact mul_neg_of_pos_of_neg (hp ψ hψ) (by linarith)
    have h3 := hlt (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le) hb
    linarith
  · intro ψ hψ
    rcases le_or_gt 0 (f ψ) with h | h
    · have hsub : Icc 0 ψ ⊆ Icc 0 b := Icc_subset_Icc_right hψ.2
      have hmono : MonotoneOn Q (Icc 0 ψ) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ψ) (hQ.mono hsub)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hd s ⟨hs.1, hs.2.trans_le hψ.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs' : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_le hψ.2⟩
          rw [(hd s hs').deriv]
          have h2 : f ψ < f s := hf (Ioo_subset_Icc_self hs') hψ hs.2
          exact mul_nonneg (hp s hs').le (by linarith)
      have h3 := hmono (left_mem_Icc.2 hψ.1) (right_mem_Icc.2 hψ.1) hψ.1
      linarith
    · have hsub : Icc ψ b ⊆ Icc 0 b := Icc_subset_Icc_left hψ.1
      have hanti : AntitoneOn Q (Icc ψ b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc ψ b) (hQ.mono hsub)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hd s ⟨hψ.1.trans_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs' : s ∈ Ioo 0 b := ⟨hψ.1.trans_lt hs.1, hs.2⟩
          rw [(hd s hs').deriv]
          have h2 : f s < f ψ := hf hψ (Ioo_subset_Icc_self hs') hs.1
          exact mul_nonpos_of_nonneg_of_nonpos (hp s hs').le (by linarith)
      have h3 := hanti (left_mem_Icc.2 hψ.2) (right_mem_Icc.2 hψ.2) hψ.2
      linarith

/-- The last part of the best path. `w` is the energy, `r` the radius of curvature, `X` the position and
`ε` the electric field. The path begins at `0` with an energy below `1 + β`, ends with the energy
`K(β)`, and stays in the ball of radius `1` with centre `1`. -/
theorem exists_last_part {β : ℝ} (hβ : 0 < β) :
    ∃ (w r : ℝ → ℝ) (X ε : ℝ → ℂ),
      ContinuousOn w (Icc 0 (endAngle 1 β)) ∧ StrictMonoOn w (Icc 0 (endAngle 1 β)) ∧
      0 < w 0 ∧ w 0 < 1 + β ∧ w (endAngle 1 β) = limitConstant β ∧
      ContinuousOn r (Icc 0 (endAngle 1 β)) ∧ (∀ ψ ∈ Icc 0 (endAngle 1 β), 0 < r ψ) ∧
      ContinuousOn X (Icc 0 (endAngle 1 β)) ∧ X 0 = 0 ∧
      (∀ ψ ∈ Icc 0 (endAngle 1 β), ‖X ψ - 1‖ ≤ 1) ∧
      ContinuousOn ε (Icc 0 (endAngle 1 β)) ∧ (∀ ψ ∈ Icc 0 (endAngle 1 β), ‖ε ψ‖ ≤ β) ∧
      (∀ ψ ∈ Ioo 0 (endAngle 1 β), HasDerivAt X (r ψ * flightDir ψ) ψ) ∧
      (∀ ψ ∈ Ioo 0 (endAngle 1 β), HasDerivAt (fun s => w s * flightDir s)
        (r ψ * (ε ψ + Complex.I * flightDir ψ)) ψ) := by
  obtain ⟨b, G, hG⟩ := exists_isProfile (θ := 1) one_pos hβ
  rw [hG.endAngle_eq one_pos hβ]
  have hb : 0 < b := lt_trans (by positivity) hG.half_pi_lt
  have hbπ : b < Real.pi := hG.lt_pi
  have hsin : ∀ ψ ∈ Ioc 0 b, 0 < Real.sin ψ := fun ψ hψ =>
    Real.sin_pos_of_pos_of_lt_pi hψ.1 (hψ.2.trans_lt hbπ)
  have hW := hG.isWeight one_pos hβ
  -- the weight `y`, continuous on the closed interval
  set y : ℝ → ℝ := fun ψ => G ψ / Real.sin ψ with hydef
  have hy0 : y 0 = 0 := by simp [hydef]
  have hyb : y b = 1 / β := hW.reaches
  have hymono : StrictMonoOn y (Ioc 0 b) := hG.strictMonoOn one_pos hβ
  have hGy : ∀ ψ ∈ Ioc 0 b, G ψ = y ψ * Real.sin ψ := fun ψ hψ =>
    (div_mul_cancel₀ _ (hsin ψ hψ).ne').symm
  have hypos : ∀ ψ ∈ Ioc 0 b, 0 < y ψ := fun ψ hψ =>
    div_pos (hG.pos ψ ⟨hψ.1, hψ.2.trans hbπ.le⟩) (hsin ψ hψ)
  have hylt : ∀ ψ ∈ Ioo 0 b, y ψ < 1 / β := fun ψ hψ => by
    rw [← hyb]; exact hymono ⟨hψ.1, hψ.2.le⟩ ⟨hb, le_rfl⟩ hψ.2
  have hynn : ∀ ψ ∈ Icc 0 b, 0 ≤ y ψ := fun ψ hψ => by
    rcases hψ.1.eq_or_lt with h | h
    · rw [← h, hy0]
    · exact (hypos ψ ⟨h, hψ.2⟩).le
  have hyle : ∀ ψ ∈ Icc 0 b, y ψ ≤ 1 / β := fun ψ hψ => by
    rcases hψ.2.eq_or_lt with h | h
    · rw [h, hyb]
    rcases hψ.1.eq_or_lt with h' | h'
    · rw [← h', hy0]; positivity
    · exact (hylt ψ ⟨h', h⟩).le
  have hyc : ContinuousOn y (Icc 0 b) := by
    intro ψ hψ
    rcases hψ.1.eq_or_lt with h | h
    · subst h
      have h2 : ContinuousWithinAt y (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hy0]; exact hW.tendsto_zero
      have h3 : ContinuousWithinAt y (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]; exact h2
      exact h3.mono Icc_subset_Ici_self
    · have h2 := hW.continuousOn ψ ⟨h, hψ.2⟩
      apply h2.mono_of_mem_nhdsWithin
      have : Icc 0 b ∩ Ioi 0 ⊆ Ioc 0 b := fun s hs => ⟨hs.2, hs.1.2⟩
      exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h)) this
  -- the function `S`
  set S : ℝ → ℝ := fun ψ => slope β (y ψ) with hSdef
  have hSc : ContinuousOn S (Icc 0 b) := (slope_lipschitz hβ).continuous.comp_continuousOn hyc
  have hSnn : ∀ ψ, 0 ≤ S ψ := fun ψ => slope_nonneg hβ _
  have hS1 : ∀ ψ, 0 < 1 - S ψ := fun ψ => by
    have h1 : S ψ ≤ 1 / (1 + β) := slope_le hβ (y ψ)
    have h2 : 1 / (1 + β) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hS0 : S 0 = 1 / (1 + β) := by simp [hSdef, hy0, slope]
  have hSb : S b = 0 := by
    have h : S b = slope β (1 / β) := congrArg (slope β) hyb
    rw [h]; exact slope_eq_zero hβ le_rfl
  have hSeq : ∀ ψ ∈ Icc 0 b, β ^ 2 * (S ψ ^ 2 + y ψ ^ 2) = (1 - S ψ) ^ 2 := fun ψ hψ => by
    have h : S ψ + β * √(S ψ ^ 2 + y ψ ^ 2) = 1 := slope_equation hβ (hynn ψ hψ) (hyle ψ hψ)
    have h2 : 1 - S ψ = β * √(S ψ ^ 2 + y ψ ^ 2) := by linarith
    rw [h2, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ, ∀ ψ, D ψ = 1 - S ψ + β ^ 2 * S ψ := ⟨_, fun _ => rfl⟩
  have hD : ∀ ψ, 0 < D ψ := fun ψ => by
    have h1 := hS1 ψ
    have h2 := mul_nonneg (sq_nonneg β) (hSnn ψ)
    rw [hDdef]; linarith
  have hDc : ContinuousOn D (Icc 0 b) := by
    rw [funext hDdef]
    exact (continuousOn_const.sub hSc).add (continuousOn_const.mul hSc)
  obtain ⟨l, hldef⟩ : ∃ l : ℝ → ℝ, ∀ ψ, l ψ = β ^ 2 * y ψ / D ψ := ⟨_, fun _ => rfl⟩
  have hlc : ContinuousOn l (Icc 0 b) := by
    rw [funext hldef]
    exact (continuousOn_const.mul hyc).div hDc fun ψ _ => (hD ψ).ne'
  have hlpos : ∀ ψ ∈ Ioo 0 b, 0 < l ψ := fun ψ hψ => by
    rw [hldef]
    exact div_pos (mul_pos (by positivity) (hypos ψ ⟨hψ.1, hψ.2.le⟩)) (hD ψ)
  -- the energy
  have hKpos : 0 < limitConstant β := massConstant_pos one_pos hβ
  obtain ⟨w, hwc, hwpos, hwb, hwd⟩ := exists_energy hb.le hKpos hlc
  have hwc' : ContinuousOn w (Icc 0 b) := hwc.continuousOn
  have hwmono : StrictMonoOn w (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) hwc'
    intro ψ hψ
    rw [interior_Icc] at hψ
    rw [(hwd ψ (Ioo_subset_Icc_self hψ)).deriv]
    exact mul_pos (hlpos ψ hψ) (hwpos ψ)
  -- derivatives of `G`, `y`, `S`
  have hGc : ContinuousOn G (Icc 0 b) := fun ψ hψ =>
    ((hG.deriv ψ ⟨hψ.1, hψ.2.trans hbπ.le⟩).continuousWithinAt).mono (Icc_subset_Icc_right hbπ.le)
  have hGd : ∀ ψ ∈ Ioo 0 b, HasDerivAt G (S ψ * Real.sin ψ) ψ := fun ψ hψ => by
    have h := (hG.deriv ψ ⟨hψ.1.le, (hψ.2.trans hbπ).le⟩).hasDerivAt
      (Icc_mem_nhds hψ.1 (hψ.2.trans hbπ))
    have he : rate 1 β ψ (G ψ) = S ψ * Real.sin ψ := by
      change slope β (y ψ) / 1 * Real.sin ψ = S ψ * Real.sin ψ
      rw [div_one]
    rwa [he] at h
  have hyd : ∀ ψ ∈ Ioo 0 b,
      HasDerivAt y (S ψ - y ψ * Real.cos ψ / Real.sin ψ) ψ := fun ψ hψ => by
    have hs := (hsin ψ ⟨hψ.1, hψ.2.le⟩).ne'
    have h := (hGd ψ hψ).fun_div (Real.hasDerivAt_sin ψ) hs
    have he : (S ψ * Real.sin ψ * Real.sin ψ - G ψ * Real.cos ψ) / Real.sin ψ ^ 2 =
        S ψ - y ψ * Real.cos ψ / Real.sin ψ := by
      rw [hGy ψ ⟨hψ.1, hψ.2.le⟩]
      field_simp
    rwa [he] at h
  have hSd : ∀ ψ ∈ Ioo 0 b,
      HasDerivAt S (-(l ψ) * (S ψ - y ψ * Real.cos ψ / Real.sin ψ)) ψ := fun ψ hψ => by
    have h := (slope_hasDerivAt hβ (hypos ψ ⟨hψ.1, hψ.2.le⟩) (hylt ψ hψ)).comp ψ (hyd ψ hψ)
    rw [hldef, hDdef]
    exact h
  -- the radius of curvature
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ → ℝ, ∀ ψ, r ψ = w ψ * (1 - S ψ) / D ψ := ⟨_, fun _ => rfl⟩
  have hrc : ContinuousOn r (Icc 0 b) := by
    rw [funext hrdef]
    exact (hwc'.mul (continuousOn_const.sub hSc)).div hDc fun ψ _ => (hD ψ).ne'
  have hrpos : ∀ ψ, 0 < r ψ := fun ψ => by
    rw [hrdef]; exact div_pos (mul_pos (hwpos ψ) (hS1 ψ)) (hD ψ)
  have hr : ∀ ψ ∈ Icc 0 b, r ψ = w ψ * (l ψ * y ψ + S ψ) := fun ψ hψ => by
    have h1 := hSeq ψ hψ
    have h2 := (hD ψ).ne'
    have h3 : (β ^ 2 * y ψ / D ψ * y ψ + S ψ) * D ψ = β ^ 2 * y ψ ^ 2 + S ψ * D ψ := by
      field_simp
    rw [hrdef, hldef, div_eq_iff h2, mul_assoc, h3, hDdef]
    linear_combination (-w ψ) * h1
  -- the two coordinates of the place
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ → ℝ, ∀ ψ, x₁ ψ = w ψ * G ψ := ⟨_, fun _ => rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ → ℝ, ∀ ψ, x₂ ψ = -(w ψ * S ψ * Real.sin ψ) := ⟨_, fun _ => rfl⟩
  have hx₁c : ContinuousOn x₁ (Icc 0 b) := by
    rw [funext hx₁]; exact hwc'.mul hGc
  have hx₂c : ContinuousOn x₂ (Icc 0 b) := by
    rw [funext hx₂]; exact ((hwc'.mul hSc).mul Real.continuous_sin.continuousOn).neg
  have hx₁d : ∀ ψ ∈ Ioo 0 b, HasDerivAt x₁ (r ψ * Real.sin ψ) ψ := fun ψ hψ => by
    have hψ' := Ioo_subset_Icc_self hψ
    have h := (hwd ψ hψ').fun_mul (hGd ψ hψ)
    rw [funext hx₁]
    convert h using 1
    rw [hr ψ hψ', hGy ψ ⟨hψ.1, hψ.2.le⟩]
    ring
  have hx₂d : ∀ ψ ∈ Ioo 0 b, HasDerivAt x₂ (-(r ψ * Real.cos ψ)) ψ := fun ψ hψ => by
    have hψ' := Ioo_subset_Icc_self hψ
    have hs := (hsin ψ ⟨hψ.1, hψ.2.le⟩).ne'
    have h := (((hwd ψ hψ').fun_mul (hSd ψ hψ)).fun_mul (Real.hasDerivAt_sin ψ)).fun_neg
    rw [funext hx₂]
    convert h using 1
    rw [hr ψ hψ']
    field_simp
    ring
  -- the ball
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, ∀ ψ, f ψ = 1 - x₁ ψ - w ψ * S ψ * Real.cos ψ :=
    ⟨_, fun _ => rfl⟩
  have hfc : ContinuousOn f (Icc 0 b) := by
    rw [funext hfdef]
    exact (continuousOn_const.sub hx₁c).sub
      ((hwc'.mul hSc).mul Real.continuous_cos.continuousOn)
  have hfd : ∀ ψ ∈ Ioo 0 b, HasDerivAt f (-(w ψ * l ψ * y ψ / Real.sin ψ)) ψ := fun ψ hψ => by
    have hψ' := Ioo_subset_Icc_self hψ
    have hs := (hsin ψ ⟨hψ.1, hψ.2.le⟩).ne'
    have h := ((hx₁d ψ hψ).const_sub 1).fun_sub
      (((hwd ψ hψ').fun_mul (hSd ψ hψ)).fun_mul (Real.hasDerivAt_cos ψ))
    rw [funext hfdef]
    convert h using 1
    rw [hr ψ hψ']
    have h4 := Real.sin_sq_add_cos_sq ψ
    field_simp
    linear_combination (w ψ * l ψ * y ψ) * h4
  have hfanti : StrictAntiOn f (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 b) hfc
    intro ψ hψ
    rw [interior_Icc] at hψ
    rw [(hfd ψ hψ).deriv, neg_lt_zero]
    have hψ' : ψ ∈ Ioc 0 b := ⟨hψ.1, hψ.2.le⟩
    exact div_pos (mul_pos (mul_pos (hwpos ψ) (hlpos ψ hψ)) (hypos ψ hψ')) (hsin ψ hψ')
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ → ℝ, ∀ ψ, Q ψ = 2 * x₁ ψ - x₁ ψ ^ 2 - x₂ ψ ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hQc : ContinuousOn Q (Icc 0 b) := by
    rw [funext hQdef]
    exact ((continuousOn_const.mul hx₁c).sub (hx₁c.pow 2)).sub (hx₂c.pow 2)
  have hQd : ∀ ψ ∈ Ioo 0 b, HasDerivAt Q (2 * r ψ * Real.sin ψ * f ψ) ψ := fun ψ hψ => by
    have h := (((hx₁d ψ hψ).const_mul 2).fun_sub ((hx₁d ψ hψ).fun_pow 2)).fun_sub
      ((hx₂d ψ hψ).fun_pow 2)
    rw [funext hQdef]
    convert h using 1
    rw [hfdef, hx₂]
    push_cast
    ring
  have hx₁0 : x₁ 0 = 0 := by rw [hx₁, hG.zero, mul_zero]
  have hx₂0 : x₂ 0 = 0 := by simp [hx₂]
  have hGb : 0 < G b := hG.pos b ⟨hb, hbπ.le⟩
  have hx₁b : x₁ b = 2 := by
    have h : limitConstant β = 2 / G b := hG.massConstant_eq one_pos hβ
    rw [hx₁, hwb, h, div_mul_cancel₀ _ hGb.ne']
  have hx₂b : x₂ b = 0 := by simp [hx₂, hSb]
  obtain ⟨hf0, hQnn⟩ := nonneg_of_deriv_sign hb hQc hfanti
    (fun ψ hψ => mul_pos (mul_pos two_pos (hrpos ψ)) (hsin ψ ⟨hψ.1, hψ.2.le⟩)) hQd
    (by rw [hQdef, hx₁0, hx₂0]; norm_num) (by rw [hQdef, hx₁b, hx₂b]; norm_num)
  have hw0 : w 0 < 1 + β := by
    rw [hfdef, hx₁0, hS0, Real.cos_zero] at hf0
    have h : w 0 * (1 / (1 + β)) < 1 := by linarith
    rw [mul_one_div, div_lt_one (by positivity)] at h
    exact h
  -- the field
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ → ℝ, ∀ ψ, ca ψ = β * y ψ / (1 - S ψ) := ⟨_, fun _ => rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ sa : ℝ → ℝ, ∀ ψ, sa ψ = β * S ψ / (1 - S ψ) := ⟨_, fun _ => rfl⟩
  have hcac : ContinuousOn ca (Icc 0 b) := by
    rw [funext hca]
    exact (continuousOn_const.mul hyc).div (continuousOn_const.sub hSc) fun ψ _ => (hS1 ψ).ne'
  have hsac : ContinuousOn sa (Icc 0 b) := by
    rw [funext hsa]
    exact (continuousOn_const.mul hSc).div (continuousOn_const.sub hSc) fun ψ _ => (hS1 ψ).ne'
  have hcs : ∀ ψ ∈ Icc 0 b, ca ψ ^ 2 + sa ψ ^ 2 = 1 := fun ψ hψ => by
    have h1 := hSeq ψ hψ
    have h2 := (hS1 ψ).ne'
    rw [hca, hsa, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h2)]
    linear_combination h1
  have hnc : Continuous flightDir :=
    continuous_iff_continuousAt.2 fun ψ => (flightDir_hasDerivAt ψ).continuousAt
  refine ⟨w, r, fun ψ => (x₁ ψ : ℂ) + (x₂ ψ : ℂ) * Complex.I,
    fun ψ => β * ((ca ψ : ℂ) + (sa ψ : ℂ) * Complex.I) * flightDir ψ,
    hwc', hwmono, hwpos 0, hw0, hwb, hrc, fun ψ _ => hrpos ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn hx₁c).add
      ((Complex.continuous_ofReal.comp_continuousOn hx₂c).mul continuousOn_const)
  · simp [hx₁0, hx₂0]
  · intro ψ hψ
    have h := hQnn ψ hψ
    rw [hQdef] at h
    have he : (x₁ ψ : ℂ) + (x₂ ψ : ℂ) * Complex.I - 1 =
        ((x₁ ψ - 1 : ℝ) : ℂ) + (x₂ ψ : ℂ) * Complex.I := by push_cast; ring
    change ‖(x₁ ψ : ℂ) + (x₂ ψ : ℂ) * Complex.I - 1‖ ≤ 1
    rw [he, Complex.norm_add_mul_I]
    exact Real.sqrt_le_one.2 (by linarith)
  · exact (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hcac).add
      ((Complex.continuous_ofReal.comp_continuousOn hsac).mul continuousOn_const))).mul
      hnc.continuousOn
  · intro ψ hψ
    have h : ‖(ca ψ : ℂ) + (sa ψ : ℂ) * Complex.I‖ = 1 := by
      rw [Complex.norm_add_mul_I, hcs ψ hψ, Real.sqrt_one]
    change ‖(β : ℂ) * ((ca ψ : ℂ) + (sa ψ : ℂ) * Complex.I) * flightDir ψ‖ ≤ β
    rw [norm_mul, norm_mul, h, norm_flightDir, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    simp
  · intro ψ hψ
    have h := (hx₁d ψ hψ).ofReal_comp.fun_add ((hx₂d ψ hψ).ofReal_comp.mul_const Complex.I)
    convert h using 1
    rw [flightDir_eq]
    push_cast
    ring
  · intro ψ hψ
    have hψ' := Ioo_subset_Icc_self hψ
    have h := (hwd ψ hψ').ofReal_comp.fun_mul (flightDir_hasDerivAt ψ)
    convert h using 1
    have h1 := (hS1 ψ).ne'
    have h2 := (hD ψ).ne'
    have e1 : r ψ * (β * ca ψ) = l ψ * w ψ := by
      rw [hrdef, hca, hldef]
      field_simp
    have e2 : r ψ * (β * sa ψ + 1) = w ψ := by
      have h3 : (1 - S ψ) * (β * (β * S ψ / (1 - S ψ)) + 1) = D ψ := by
        rw [hDdef]; field_simp; ring
      rw [hrdef, hsa, div_mul_eq_mul_div, mul_assoc, h3, mul_div_cancel_right₀ _ h2]
    have e1' : (r ψ : ℂ) * (β * ca ψ) = l ψ * w ψ := by exact_mod_cast e1
    have e2' : (r ψ : ℂ) * (β * sa ψ + 1) = w ψ := by exact_mod_cast e2
    push_cast
    linear_combination flightDir ψ * e1' + flightDir ψ * Complex.I * e2'

end HillasLimit
