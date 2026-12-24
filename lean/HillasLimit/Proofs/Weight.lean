-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Slope
public import HillasLimit.Proofs.Ode

/-!
# The weight `G = y sin ψ`

`G` solves the ordinary differential equation `G' = S(G / sin ψ) sin ψ / θ` with `G(0) = 0`. Its right
side is bounded, continuous in `ψ`, and has the Lipschitz constant `β / θ` in `G`, also at `ψ = 0`.
-/

@[expose] public section

namespace HillasLimit

open Set Filter
open scoped Topology

/-- The right side of the equation for `G`. (At `ψ = 0` and `ψ = π` it is `0`.) -/
noncomputable def rate (θ β ψ g : ℝ) : ℝ := slope β (g / Real.sin ψ) / θ * Real.sin ψ

/-- `G` is the weight for `θ` and `β`, and `ψT` is the angle where `G / sin ψ` reaches `1/β`. -/
structure IsProfile (θ β ψT : ℝ) (G : ℝ → ℝ) : Prop where
  half_pi_lt : Real.pi / 2 < ψT
  lt_pi : ψT < Real.pi
  zero : G 0 = 0
  deriv : ∀ ψ ∈ Icc 0 Real.pi, HasDerivWithinAt G (rate θ β ψ (G ψ)) (Icc 0 Real.pi) ψ
  pos : ∀ ψ ∈ Ioc 0 Real.pi, 0 < G ψ
  lt : ∀ ψ ∈ Ioo 0 ψT, G ψ < Real.sin ψ / β
  at_end : G ψT = Real.sin ψT / β
  const : ∀ ψ ∈ Icc ψT Real.pi, G ψ = G ψT

private theorem rate_sub_le {θ β ψ : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hψ : ψ ∈ Icc 0 Real.pi) (g h : ℝ) :
    |rate θ β ψ g - rate θ β ψ h| ≤ β / θ * |g - h| := by
  have hs : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc hψ
  rcases hs.eq_or_lt with h0 | h0
  · simp only [rate, ← h0, mul_zero, sub_self, abs_zero]
    positivity
  · have h1 := (slope_lipschitz hβ).dist_le_mul (g / Real.sin ψ) (h / Real.sin ψ)
    rw [Real.coe_toNNReal _ hβ.le, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos h0] at h1
    have h2 : rate θ β ψ g - rate θ β ψ h =
        (slope β (g / Real.sin ψ) - slope β (h / Real.sin ψ)) * (Real.sin ψ / θ) := by
      unfold rate
      ring
    rw [h2, abs_mul, abs_of_pos (show 0 < Real.sin ψ / θ by positivity)]
    calc |slope β (g / Real.sin ψ) - slope β (h / Real.sin ψ)| * (Real.sin ψ / θ)
        ≤ β * (|g - h| / Real.sin ψ) * (Real.sin ψ / θ) := by gcongr
      _ = β / θ * |g - h| := by field_simp

private theorem rate_nonneg {θ β ψ : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hψ : ψ ∈ Icc 0 Real.pi) (g : ℝ) :
    0 ≤ rate θ β ψ g :=
  mul_nonneg (div_nonneg (slope_nonneg hβ _) hθ.le) (Real.sin_nonneg_of_mem_Icc hψ)

private theorem abs_rate_le {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (ψ g : ℝ) :
    ‖rate θ β ψ g‖ ≤ |Real.sin ψ| / θ := by
  have h1 : slope β (g / Real.sin ψ) ≤ 1 := by
    refine (slope_le hβ _).trans ?_
    rw [div_le_one (by positivity)]
    linarith
  rw [Real.norm_eq_abs, rate, abs_mul, abs_div, abs_of_nonneg (slope_nonneg hβ _), abs_of_pos hθ,
    div_mul_eq_mul_div]
  gcongr
  nlinarith [abs_nonneg (Real.sin ψ)]

private theorem rate_continuous {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (g : ℝ) :
    Continuous fun ψ => rate θ β ψ g := by
  rw [continuous_iff_continuousAt]
  intro ψ
  by_cases h : Real.sin ψ = 0
  · have h2 : Tendsto (fun s => |Real.sin s| / θ) (𝓝 ψ) (𝓝 0) := by
      have h4 := ((Real.continuous_sin.abs).div_const θ).tendsto ψ
      simpa [h] using h4
    have h3 : rate θ β ψ g = 0 := by simp [rate, h]
    rw [ContinuousAt, h3]
    exact squeeze_zero_norm (fun s => abs_rate_le hθ hβ s g) h2
  · unfold rate
    have h1 : ContinuousAt (fun s => g / Real.sin s) ψ :=
      continuousAt_const.div Real.continuous_sin.continuousAt h
    have h2 : ContinuousAt (fun s => slope β (g / Real.sin s)) ψ :=
      ContinuousAt.comp (g := slope β) (slope_lipschitz hβ).continuous.continuousAt h1
    exact (h2.div_const θ).mul Real.continuous_sin.continuousAt

/-- Existence of a solution on the whole interval `[0, π]` (Picard and Lindelöf). -/
theorem exists_solution {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧
      ∀ ψ ∈ Icc 0 Real.pi, HasDerivWithinAt G (rate θ β ψ (G ψ)) (Icc 0 Real.pi) ψ := by
  refine exists_solution_of_bounded (f := rate θ β) (K := Real.toNNReal (β / θ))
    (M := Real.toNNReal (1 / θ)) Real.pi_pos.le (fun ψ hψ => ?_)
    (fun g => (rate_continuous hθ hβ g).continuousOn) (fun ψ _ g => ?_) 0
  · refine LipschitzWith.of_dist_le_mul fun g h => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    exact rate_sub_le hθ hβ hψ g h
  · rw [Real.coe_toNNReal _ (by positivity)]
    refine (abs_rate_le hθ hβ ψ g).trans ?_
    gcongr
    exact Real.abs_sin_le_one ψ

/-- Two solutions on `[0, b]` with the same value at one point of `[0, b]` are equal. -/
theorem solution_unique {θ β b : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hb : 0 ≤ b) (hb' : b ≤ Real.pi)
    {G H : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 b)) (hH : ContinuousOn H (Icc 0 b))
    (dG : ∀ ψ ∈ Ioo 0 b, HasDerivAt G (rate θ β ψ (G ψ)) ψ)
    (dH : ∀ ψ ∈ Ioo 0 b, HasDerivAt H (rate θ β ψ (H ψ)) ψ)
    {s : ℝ} (hs : s ∈ Icc 0 b) (h : G s = H s) : EqOn G H (Icc 0 b) := by
  have hL : 0 ≤ β / θ := by positivity
  have dD : ∀ ψ ∈ Ioo 0 b, HasDerivAt (fun x => (G x - H x) * (G x - H x))
      (2 * ((G ψ - H ψ) * (rate θ β ψ (G ψ) - rate θ β ψ (H ψ)))) ψ := fun ψ hψ =>
    (((dG ψ hψ).fun_sub (dH ψ hψ)).fun_mul ((dG ψ hψ).fun_sub (dH ψ hψ))).congr_deriv (by ring)
  have bound : ∀ ψ ∈ Ioo 0 b, |(G ψ - H ψ) * (rate θ β ψ (G ψ) - rate θ β ψ (H ψ))| ≤
      β / θ * ((G ψ - H ψ) * (G ψ - H ψ)) := fun ψ hψ => by
    have h1 := rate_sub_le hθ hβ ⟨hψ.1.le, hψ.2.le.trans hb'⟩ (G ψ) (H ψ)
    rw [abs_mul, ← abs_mul_abs_self (G ψ - H ψ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (G ψ - H ψ))]
  have cD : ContinuousOn (fun x => (G x - H x) * (G x - H x)) (Icc 0 b) :=
    (hG.sub hH).mul (hG.sub hH)
  have dE : ∀ k ψ : ℝ, HasDerivAt (fun x => Real.exp (k * x)) (k * Real.exp (k * ψ)) ψ :=
    fun k ψ => ((((hasDerivAt_id ψ).const_mul k).exp).congr_deriv (by simp [mul_comm]))
  have cE : ∀ k : ℝ, Continuous fun x : ℝ => Real.exp (k * x) := fun k => by fun_prop
  have down : AntitoneOn (fun x => (G x - H x) * (G x - H x) * Real.exp (-(2 * (β / θ)) * x))
      (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cD.mul (cE _).continuousOn) ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun ψ hψ => ((dD ψ hψ).fun_mul (dE _ ψ)).differentiableAt.differentiableWithinAt
    · intro ψ hψ
      rw [((dD ψ hψ).fun_mul (dE _ ψ)).deriv]
      have h1 := (abs_le.1 (bound ψ hψ)).2
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.exp_pos (-(2 * (β / θ)) * ψ)).le]
  have up : MonotoneOn (fun x => (G x - H x) * (G x - H x) * Real.exp (2 * (β / θ) * x))
      (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cD.mul (cE _).continuousOn) ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun ψ hψ => ((dD ψ hψ).fun_mul (dE _ ψ)).differentiableAt.differentiableWithinAt
    · intro ψ hψ
      rw [((dD ψ hψ).fun_mul (dE _ ψ)).deriv]
      have h1 := (abs_le.1 (bound ψ hψ)).1
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.exp_pos (2 * (β / θ) * ψ)).le]
  intro ψ hψ
  have h2 : (G ψ - H ψ) * (G ψ - H ψ) ≤ 0 := by
    rcases le_total s ψ with h1 | h1
    · have h3 := down hs hψ h1
      simp only [h, sub_self, zero_mul] at h3
      exact nonpos_of_mul_nonpos_left h3 (Real.exp_pos _)
    · have h3 := up hψ hs h1
      simp only [h, sub_self, zero_mul] at h3
      exact nonpos_of_mul_nonpos_left h3 (Real.exp_pos _)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _)))

theorem exists_isProfile {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) : ∃ ψT G, IsProfile θ β ψT G := by
  obtain ⟨G, h0, hd⟩ := exists_solution hθ hβ
  have hπ := Real.pi_pos
  have cont : ContinuousOn G (Icc 0 Real.pi) := fun ψ hψ => (hd ψ hψ).continuousWithinAt
  have dat : ∀ ψ ∈ Ioo 0 Real.pi, HasDerivAt G (rate θ β ψ (G ψ)) ψ := fun ψ hψ =>
    (hd ψ (Ioo_subset_Icc_self hψ)).hasDerivAt (Icc_mem_nhds hψ.1 hψ.2)
  have mono : MonotoneOn G (Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont ?_ ?_ <;> rw [interior_Icc]
    · exact fun ψ hψ => (dat ψ hψ).differentiableAt.differentiableWithinAt
    · intro ψ hψ
      rw [(dat ψ hψ).deriv]
      exact rate_nonneg hθ hβ (Ioo_subset_Icc_self hψ) _
  have nonneg : ∀ ψ ∈ Icc 0 Real.pi, 0 ≤ G ψ := fun ψ hψ => by
    rw [← h0]
    exact mono (left_mem_Icc.2 hπ.le) hψ hψ.1
  have pos : ∀ ψ ∈ Ioc 0 Real.pi, 0 < G ψ := by
    intro ψ hψ
    refine (nonneg ψ ⟨hψ.1.le, hψ.2⟩).lt_of_ne fun hz => ?_
    have hm : ψ / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [hψ.1], by linarith [hψ.1, hψ.2]⟩
    have hzero : ∀ x ∈ Ioo 0 ψ, G x = 0 := fun x hx => by
      have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1.le, hx.2.le.trans hψ.2⟩
      refine le_antisymm ?_ (nonneg x hx')
      rw [hz]
      exact mono hx' ⟨hψ.1.le, hψ.2⟩ hx.2.le
    have hm' : ψ / 2 ∈ Ioo 0 ψ := ⟨hm.1, by linarith [hψ.1]⟩
    have h1 : HasDerivAt G 0 (ψ / 2) := by
      refine (hasDerivAt_const (ψ / 2) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hm'.1 hm'.2] with x hx
      exact hzero x hx
    have h2 := (dat _ hm).unique h1
    rw [hzero _ hm'] at h2
    have h3 : 0 < rate θ β (ψ / 2) 0 := by
      rw [rate, zero_div]
      exact mul_pos (div_pos (slope_pos hβ (by positivity)) hθ) (Real.sin_pos_of_mem_Ioo hm)
    exact h3.ne' h2
  have rate_zero : ∀ ψ ∈ Ioo 0 Real.pi, ∀ g, Real.sin ψ / β ≤ g → rate θ β ψ g = 0 := by
    intro ψ hψ g hg
    have hs := Real.sin_pos_of_mem_Ioo hψ
    have h1 : 1 / β ≤ g / Real.sin ψ := by
      rw [le_div_iff₀ hs]
      calc 1 / β * Real.sin ψ = Real.sin ψ / β := by ring
        _ ≤ g := hg
    rw [rate, slope_eq_zero hβ h1, zero_div, zero_mul]
  have early : ∀ ψ ∈ Ioc 0 (Real.pi / 2), G ψ < Real.sin ψ / β := by
    intro ψ hψ
    by_contra hc
    push Not at hc
    have hψ' : ψ ≤ Real.pi := by linarith [hψ.2]
    have h1 := solution_unique hθ hβ hψ.1.le hψ' (H := fun _ => G ψ)
      (cont.mono (Icc_subset_Icc_right hψ')) continuousOn_const
      (fun x hx => dat x ⟨hx.1, hx.2.trans_le hψ'⟩)
      (fun x hx => by
        rw [rate_zero x ⟨hx.1, hx.2.trans_le hψ'⟩]
        · exact hasDerivAt_const _ _
        · refine le_trans ?_ hc
          gcongr
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hψ.2 hx.2.le)
      (right_mem_Icc.2 hψ.1.le) rfl (left_mem_Icc.2 hψ.1.le)
    simp only [h0] at h1
    exact (pos ψ ⟨hψ.1, hψ'⟩).ne h1
  have hclosed : IsClosed {ψ ∈ Icc (Real.pi / 2) Real.pi | Real.sin ψ / β ≤ G ψ} :=
    isClosed_Icc.isClosed_le (Real.continuous_sin.div_const β).continuousOn
      (cont.mono (Icc_subset_Icc_left (by linarith)))
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed (sep_subset _ _)
  obtain ⟨ψT, ⟨hT, hTge⟩, hmin⟩ := hcompact.exists_isLeast
    ⟨Real.pi, ⟨by linarith, le_rfl⟩, by
      rw [Real.sin_pi, zero_div]
      exact (pos _ ⟨hπ, le_rfl⟩).le⟩
  have hT1 : Real.pi / 2 < ψT := by
    refine hT.1.lt_of_ne fun h => ?_
    have h1 := early ψT ⟨by linarith, h.ge⟩
    linarith
  have hT0 : 0 < ψT := by linarith
  have hlt : ∀ ψ ∈ Ioo 0 ψT, G ψ < Real.sin ψ / β := by
    intro ψ hψ
    rcases le_total ψ (Real.pi / 2) with h | h
    · exact early ψ ⟨hψ.1, h⟩
    · by_contra hc
      push Not at hc
      exact absurd (hmin ⟨⟨h, hψ.2.le.trans hT.2⟩, hc⟩) (not_le.2 hψ.2)
  have hTeq : G ψT = Real.sin ψT / β := by
    refine le_antisymm ?_ hTge
    have hmem : Ioo 0 ψT ∈ 𝓝[<] ψT := Ioo_mem_nhdsLT hT0
    have h1 : Tendsto G (𝓝[<] ψT) (𝓝 (G ψT)) :=
      (cont ψT ⟨hT0.le, hT.2⟩).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hmem fun x hx => ⟨hx.1.le, hx.2.le.trans hT.2⟩))
    have h2 : Tendsto (fun x => Real.sin x / β) (𝓝[<] ψT) (𝓝 (Real.sin ψT / β)) :=
      ((Real.continuous_sin.div_const β).tendsto ψT).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 h2 (mem_of_superset hmem fun x hx => (hlt x hx).le)
  have hT2 : ψT < Real.pi := by
    refine hT.2.lt_of_ne fun h => ?_
    have h1 := pos ψT ⟨hT0, hT.2⟩
    rw [hTeq, h, Real.sin_pi, zero_div] at h1
    exact lt_irrefl _ h1
  refine ⟨ψT, G, hT1, hT2, h0, hd, pos, hlt, hTeq, fun ψ hψ => ?_⟩
  refine le_antisymm ?_ (mono ⟨hT0.le, hT.2⟩ ⟨hT0.le.trans hψ.1, hψ.2⟩ hψ.1)
  have anti : AntitoneOn G (Icc ψT Real.pi) := by
    have sub : ∀ x ∈ Ioo ψT Real.pi, x ∈ Ioo 0 Real.pi := fun x hx => ⟨hT0.trans hx.1, hx.2⟩
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont.mono (Icc_subset_Icc_left hT0.le)) ?_ ?_
      <;> rw [interior_Icc]
    · exact fun x hx => (dat x (sub x hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(dat x (sub x hx)).deriv, rate_zero x (sub x hx)]
      have h1 := mono ⟨hT0.le, hT.2⟩ (Ioo_subset_Icc_self (sub x hx)) hx.1.le
      refine le_trans ?_ h1
      rw [hTeq, ← Real.sin_pi_sub x, ← Real.sin_pi_sub ψT]
      gcongr
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2]) (by linarith) (by linarith [hx.1])
  exact anti (left_mem_Icc.2 hT.2) hψ hψ.1

end HillasLimit
