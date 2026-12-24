-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Weight

/-!
# Properties of the weight: comparison, uniqueness, growth, and the constant
-/

@[expose] public section

namespace HillasLimit

open Set Filter
open scoped Topology

private theorem rate_nonneg {θ β ψ : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hψ : ψ ∈ Icc 0 Real.pi) (g : ℝ) :
    0 ≤ rate θ β ψ g :=
  mul_nonneg (div_nonneg (slope_nonneg hβ _) hθ.le) (Real.sin_nonneg_of_mem_Icc hψ)

private theorem rate_anti {θ β ψ g h : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hψ : ψ ∈ Icc 0 Real.pi)
    (hgh : g ≤ h) : rate θ β ψ h ≤ rate θ β ψ g := by
  have hs := Real.sin_nonneg_of_mem_Icc hψ
  have h1 := slope_antitone hβ (div_le_div_of_nonneg_right hgh hs)
  unfold rate
  gcongr

private theorem rate_sub_le {θ β ψ g h : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hψ : ψ ∈ Ioo 0 Real.pi)
    (hgh : g ≤ h) : rate θ β ψ g - rate θ β ψ h ≤ β / θ * (h - g) := by
  have h0 := Real.sin_pos_of_mem_Ioo hψ
  have h1 := (slope_lipschitz hβ).dist_le_mul (g / Real.sin ψ) (h / Real.sin ψ)
  rw [Real.coe_toNNReal _ hβ.le, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos h0, abs_sub_comm g h, abs_of_nonneg (sub_nonneg.2 hgh)] at h1
  have h2 : rate θ β ψ g - rate θ β ψ h =
      (slope β (g / Real.sin ψ) - slope β (h / Real.sin ψ)) * (Real.sin ψ / θ) := by
    unfold rate
    ring
  rw [h2]
  calc (slope β (g / Real.sin ψ) - slope β (h / Real.sin ψ)) * (Real.sin ψ / θ)
      ≤ β * ((h - g) / Real.sin ψ) * (Real.sin ψ / θ) := by
        have h3 := (le_abs_self _).trans h1
        gcongr
    _ = β / θ * (h - g) := by field_simp

private theorem IsProfile.cont {θ β ψT : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G) :
    ContinuousOn G (Icc 0 Real.pi) := fun ψ hψ => (hG.deriv ψ hψ).continuousWithinAt

private theorem IsProfile.hasDerivAt {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G)
    (hψ : ψ ∈ Ioo 0 Real.pi) : HasDerivAt G (rate θ β ψ (G ψ)) ψ :=
  (hG.deriv ψ (Ioo_subset_Icc_self hψ)).hasDerivAt (Icc_mem_nhds hψ.1 hψ.2)

private theorem IsProfile.hasDerivWithinAt_Ici {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G)
    (hψ : ψ ∈ Ico 0 Real.pi) : HasDerivWithinAt G (rate θ β ψ (G ψ)) (Ici ψ) ψ :=
  (hG.deriv ψ (Ico_subset_Icc_self hψ)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hψ.2) (Icc_subset_Icc_left hψ.1))

private theorem IsProfile.angle_pos {θ β ψT : ℝ} {G : ℝ → ℝ} (hG : IsProfile θ β ψT G) : 0 < ψT := by
  linarith [hG.half_pi_lt, Real.pi_pos]

private theorem IsProfile.one_sub_cos_bound {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hψ : ψ ∈ Icc 0 Real.pi) :
    G ψ ≤ (1 - Real.cos ψ) / (θ * (1 + β)) := by
  have hd : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (fun x => (1 - Real.cos x) / (θ * (1 + β)) - G x)
      (Real.sin x / (θ * (1 + β)) - rate θ β x (G x)) x := fun x hx =>
    ((((Real.hasDerivAt_cos x).const_sub 1).div_const _).fun_sub (hG.hasDerivAt hx)).congr_deriv
      (by rw [neg_neg])
  have mono : MonotoneOn (fun x => (1 - Real.cos x) / (θ * (1 + β)) - G x) (Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (((continuous_const.sub Real.continuous_cos).div_const _).continuousOn.sub hG.cont) ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x hx).deriv, sub_nonneg]
      have hs := Real.sin_pos_of_mem_Ioo hx
      calc rate θ β x (G x) ≤ 1 / (1 + β) / θ * Real.sin x := by
            unfold rate
            gcongr
            exact slope_le hβ _
        _ = Real.sin x / (θ * (1 + β)) := by field_simp
  have h1 := mono (left_mem_Icc.2 Real.pi_pos.le) hψ hψ.1
  simp only [hG.zero, Real.cos_zero, sub_self, zero_div] at h1
  linarith

/-- **Comparison** (step 6 of the proof of Proposition 2.5). A continuous function `g` with `g(0) ≤ 0`
whose right derivative is at most a rate `F` that nowhere exceeds the rate of `G` stays below `G`. -/
theorem IsProfile.comparison {θ β ψT b : ℝ} {G g g' : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hb : 0 ≤ b) (hb' : b ≤ Real.pi) (hg : ContinuousOn g (Icc 0 b))
    (h0 : g 0 ≤ 0) (hd : ∀ ψ ∈ Ico 0 b, HasDerivWithinAt g (g' ψ) (Ici ψ) ψ)
    (h : ∀ ψ ∈ Ico 0 b, g' ψ ≤ rate θ β ψ (g ψ)) : g b ≤ G b := by
  have key : ∀ ε > 0, g b ≤ G b + ε * (1 + b) := by
    intro ε hε
    refine image_le_of_deriv_right_lt_deriv_boundary' (B := fun ψ => G ψ + ε * (1 + ψ))
      (B' := fun ψ => rate θ β ψ (G ψ) + ε) hg hd ?_ ?_ (fun ψ hψ => ?_) (fun ψ hψ heq => ?_)
      (right_mem_Icc.2 hb)
    · simp only [hG.zero]
      linarith
    · exact (hG.cont.mono (Icc_subset_Icc_right hb')).add (by fun_prop)
    · refine (hG.hasDerivWithinAt_Ici ⟨hψ.1, hψ.2.trans_le hb'⟩).fun_add ?_
      exact ((((hasDerivAt_id ψ).const_add 1).const_mul ε).congr_deriv
        (by simp)).hasDerivWithinAt
    · have h1 : G ψ ≤ g ψ := by
        rw [heq]
        have : 0 ≤ ε * (1 + ψ) := mul_nonneg hε.le (by linarith [hψ.1])
        linarith
      have h2 := rate_anti hθ hβ ⟨hψ.1, hψ.2.le.trans hb'⟩ h1
      linarith [h ψ hψ]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < 1 + b := by linarith
  have h2 := key (ε / (1 + b)) (by positivity)
  rwa [div_mul_cancel₀ _ h1.ne'] at h2

/-- The numerator of the derivative of `G / sin ψ` is positive before `ψT`. -/
private theorem IsProfile.numerator_pos {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hψ : ψ ∈ Ioo 0 ψT) :
    0 < rate θ β ψ (G ψ) * Real.sin ψ - G ψ * Real.cos ψ := by
  have hπ := Real.pi_pos
  have hψπ : ψ < Real.pi := hψ.2.trans hG.lt_pi
  have hs := Real.sin_pos_of_mem_Ioo ⟨hψ.1, hψπ⟩
  have hGpos := hG.pos ψ ⟨hψ.1, hψπ.le⟩
  have hy : G ψ / Real.sin ψ < 1 / β := by
    rw [div_lt_iff₀ hs]
    calc G ψ < Real.sin ψ / β := hG.lt ψ hψ
      _ = 1 / β * Real.sin ψ := by ring
  have hr : 0 < rate θ β ψ (G ψ) := mul_pos (div_pos (slope_pos hβ hy) hθ) hs
  rcases le_total (Real.pi / 2) ψ with h | h
  · have hc : Real.cos ψ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    nlinarith [mul_pos hr hs, mul_nonneg hGpos.le (neg_nonneg.2 hc)]
  by_contra hneg
  push Not at hneg
  set y := G ψ / Real.sin ψ with hydef
  have hyG : G ψ = y * Real.sin ψ := by rw [hydef, div_mul_cancel₀ _ hs.ne']
  have hypos : 0 < y := div_pos hGpos hs
  have hend : slope β y / θ * Real.sin ψ ≤ y * Real.cos ψ := by
    have h1 : slope β y / θ * Real.sin ψ * Real.sin ψ ≤ y * Real.cos ψ * Real.sin ψ := by
      have h2 : rate θ β ψ (G ψ) = slope β y / θ * Real.sin ψ := rfl
      rw [h2, hyG] at hneg
      linarith
    exact le_of_mul_le_mul_right h1 hs
  -- `y sin x` grows faster than the equation demands for `x < ψ`
  have super : ∀ x ∈ Ico 0 ψ, rate θ β x (y * Real.sin x) < y * Real.cos x := by
    intro x hx
    have hcos : Real.cos ψ < Real.cos x := Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hψπ.le hx.2
    have hS := slope_nonneg hβ y
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, rate, Real.sin_zero, mul_zero, Real.cos_zero, mul_one]
      exact hypos
    · have hsx := Real.sin_pos_of_mem_Ioo ⟨h0, hx.2.trans hψπ⟩
      have hle : Real.sin x ≤ Real.sin ψ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hx.2.le
      rw [rate, mul_div_cancel_right₀ _ hsx.ne']
      calc slope β y / θ * Real.sin x ≤ slope β y / θ * Real.sin ψ := by gcongr
        _ ≤ y * Real.cos ψ := hend
        _ < y * Real.cos x := by gcongr
  have cG : ContinuousOn G (Icc 0 ψ) := hG.cont.mono (Icc_subset_Icc_right hψπ.le)
  have ch : Continuous fun x => y * Real.sin x := by fun_prop
  have dh : ∀ x, HasDerivAt (fun x => y * Real.sin x) (y * Real.cos x) x := fun x =>
    (Real.hasDerivAt_sin x).const_mul y
  have below : ∀ x ∈ Icc 0 ψ, G x ≤ y * Real.sin x := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary' cG
      (fun t ht => hG.hasDerivWithinAt_Ici ⟨ht.1, ht.2.trans hψπ⟩) (by simp [hG.zero])
      ch.continuousOn (fun t _ => (dh t).hasDerivWithinAt) (fun t ht hGt => ?_) hx
    rw [hGt]
    exact super t ht
  have dE : ∀ x, HasDerivAt (fun x => Real.exp (β / θ * x)) (β / θ * Real.exp (β / θ * x)) x :=
    fun x => ((((hasDerivAt_id x).const_mul (β / θ)).exp).congr_deriv (by simp [mul_comm]))
  have dD : ∀ x ∈ Ioo 0 ψ, HasDerivAt (fun x => (y * Real.sin x - G x) * Real.exp (β / θ * x))
      ((y * Real.cos x - rate θ β x (G x)) * Real.exp (β / θ * x) +
        (y * Real.sin x - G x) * (β / θ * Real.exp (β / θ * x))) x := fun x hx =>
    ((dh x).fun_sub (hG.hasDerivAt ⟨hx.1, hx.2.trans hψπ⟩)).fun_mul (dE x)
  have mono : StrictMonoOn (fun x => (y * Real.sin x - G x) * Real.exp (β / θ * x)) (Icc 0 ψ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((ch.continuousOn.sub cG).mul (by fun_prop)) ?_
    rw [interior_Icc]
    intro x hx
    rw [(dD x hx).deriv]
    have h1 := super x (Ioo_subset_Ico_self hx)
    have h2 := rate_sub_le hθ hβ ⟨hx.1, hx.2.trans hψπ⟩ (below x (Ioo_subset_Icc_self hx))
    have h3 : 0 < y * Real.cos x - rate θ β x (G x) + β / θ * (y * Real.sin x - G x) := by linarith
    calc 0 < (y * Real.cos x - rate θ β x (G x) + β / θ * (y * Real.sin x - G x)) *
          Real.exp (β / θ * x) := mul_pos h3 (Real.exp_pos _)
      _ = _ := by ring
  have h1 := mono (left_mem_Icc.2 hψ.1.le) (right_mem_Icc.2 hψ.1.le) hψ.1
  simp only [Real.sin_zero, mul_zero, hG.zero, sub_self, zero_mul, ← hyG, lt_irrefl] at h1

/-- `G / sin ψ` is strictly increasing up to `ψT`. -/
theorem IsProfile.strictMonoOn {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : StrictMonoOn (fun ψ => G ψ / Real.sin ψ) (Ioc 0 ψT) := by
  have hsin : ∀ ψ ∈ Ioc 0 ψT, 0 < Real.sin ψ := fun ψ hψ =>
    Real.sin_pos_of_mem_Ioo ⟨hψ.1, hψ.2.trans_lt hG.lt_pi⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
  · exact (hG.cont.mono fun ψ hψ => ⟨hψ.1.le, hψ.2.trans hG.lt_pi.le⟩).div
      Real.continuous_sin.continuousOn fun ψ hψ => (hsin ψ hψ).ne'
  · rw [interior_Ioc]
    intro ψ hψ
    have hs := hsin ψ (Ioo_subset_Ioc_self hψ)
    rw [((hG.hasDerivAt ⟨hψ.1, hψ.2.trans hG.lt_pi⟩).fun_div (Real.hasDerivAt_sin ψ) hs.ne').deriv]
    exact div_pos (hG.numerator_pos hθ hβ hψ) (by positivity)

/-- `G / sin ψ` is a weight in the sense of Lemma 2.1. -/
theorem IsProfile.isWeight {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : IsWeight θ β ψT (fun ψ => G ψ / Real.sin ψ) := by
  have hsin : ∀ ψ ∈ Ioc 0 ψT, 0 < Real.sin ψ := fun ψ hψ =>
    Real.sin_pos_of_mem_Ioo ⟨hψ.1, hψ.2.trans_lt hG.lt_pi⟩
  have hpos : ∀ ψ ∈ Ioc 0 ψT, 0 < G ψ / Real.sin ψ := fun ψ hψ =>
    div_pos (hG.pos ψ ⟨hψ.1, hψ.2.trans hG.lt_pi.le⟩) (hsin ψ hψ)
  have hlt : ∀ ψ ∈ Ioo 0 ψT, G ψ / Real.sin ψ < 1 / β := fun ψ hψ => by
    rw [div_lt_iff₀ (hsin ψ (Ioo_subset_Ioc_self hψ))]
    calc G ψ < Real.sin ψ / β := hG.lt ψ hψ
      _ = 1 / β * Real.sin ψ := by ring
  have hT : G ψT / Real.sin ψT = 1 / β := by
    have hs := hsin ψT ⟨hG.angle_pos, le_rfl⟩
    rw [hG.at_end]
    field_simp
  refine ⟨hG.angle_pos, ?_, ⟨1 / β, fun ψ hψ => ?_⟩, fun ψ hψ => ?_, ?_,
    fun ψ hψ => (hlt ψ hψ).ne, hT⟩
  · exact (hG.cont.mono fun ψ hψ => ⟨hψ.1.le, hψ.2.trans hG.lt_pi.le⟩).div
      Real.continuous_sin.continuousOn fun ψ hψ => (hsin ψ hψ).ne'
  · rw [abs_of_pos (hpos ψ hψ)]
    rcases hψ.2.eq_or_lt with h | h
    · rw [h, hT]
    · exact (hlt ψ ⟨hψ.1, h⟩).le
  · refine (hG.hasDerivAt ⟨hψ.1, hψ.2.trans hG.lt_pi⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hψ.1 hψ.2] with s hs
    exact div_mul_cancel₀ _ (hsin s (Ioo_subset_Ioc_self hs)).ne'
  · have hlim : Tendsto (fun ψ : ℝ => Real.pi / (4 * (θ * (1 + β))) * ψ) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun ψ : ℝ => Real.pi / (4 * (θ * (1 + β))) * ψ := by fun_prop
      have h2 := h1.tendsto 0
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hmem : Ioo 0 (Real.pi / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    refine squeeze_zero' (mem_of_superset hmem fun ψ hψ => ?_)
      (mem_of_superset hmem fun ψ hψ => ?_) hlim
    · exact (hpos ψ ⟨hψ.1, hψ.2.le.trans hG.half_pi_lt.le⟩).le
    · have hs := hsin ψ ⟨hψ.1, hψ.2.le.trans hG.half_pi_lt.le⟩
      have hπ := Real.pi_pos
      have h0 := hψ.1
      have h1 := hG.one_sub_cos_bound hθ hβ (ψ := ψ) ⟨hψ.1.le, by linarith [hψ.2]⟩
      have h2 := Real.one_sub_sq_div_two_le_cos (x := ψ)
      have h3 := Real.mul_le_sin hψ.1.le hψ.2.le
      change G ψ / Real.sin ψ ≤ Real.pi / (4 * (θ * (1 + β))) * ψ
      rw [div_le_iff₀ hs]
      calc G ψ ≤ (1 - Real.cos ψ) / (θ * (1 + β)) := h1
        _ ≤ (ψ ^ 2 / 2) / (θ * (1 + β)) := by
            gcongr
            linarith
        _ = Real.pi / (4 * (θ * (1 + β))) * ψ * (2 / Real.pi * ψ) := by
            field_simp
            ring
        _ ≤ Real.pi / (4 * (θ * (1 + β))) * ψ * Real.sin ψ := by gcongr

/-- Uniqueness of the weight and of the angle where it reaches `1/β`. -/
theorem IsWeight.unique {θ β ψT ψ' : ℝ} {G y : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hy : IsWeight θ β ψ' y) :
    ψ' = ψT ∧ EqOn y (fun ψ => G ψ / Real.sin ψ) (Ioc 0 ψ') := by
  have hTpos := hG.angle_pos
  set b := min ψ' ψT with hbdef
  have hb0 : 0 < b := lt_min hy.pos hTpos
  have hbψ : b ≤ ψ' := min_le_left _ _
  have hbT : b ≤ ψT := min_le_right _ _
  have hbπ : b ≤ Real.pi := hbT.trans hG.lt_pi.le
  have hsin : ∀ ψ ∈ Ioc 0 ψT, 0 < Real.sin ψ := fun ψ hψ =>
    Real.sin_pos_of_mem_Ioo ⟨hψ.1, hψ.2.trans_lt hG.lt_pi⟩
  have cH : ContinuousOn (fun s => y s * Real.sin s) (Icc 0 b) := by
    intro ψ hψ
    rcases hψ.1.eq_or_lt with h0 | h0
    · subst h0
      obtain ⟨M, hM⟩ := hy.bounded
      have h1 : Tendsto (fun s => M * |Real.sin s|) (𝓝[Icc 0 b] 0) (𝓝 0) := by
        have h2 : Continuous fun s => M * |Real.sin s| := by fun_prop
        have h3 := h2.tendsto 0
        simp only [Real.sin_zero, abs_zero, mul_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      rw [ContinuousWithinAt, Real.sin_zero, mul_zero]
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases hs.1.eq_or_lt with h4 | h4
      · simp [← h4]
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM s ⟨h4, hs.2.trans hbψ⟩) (abs_nonneg _)
    · have h1 : ContinuousWithinAt y (Icc 0 b) ψ := by
        refine (hy.continuousOn ψ ⟨h0, hψ.2.trans hbψ⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)]
          with s hs hs'
        exact ⟨hs', hs.2.trans hbψ⟩
      exact h1.mul Real.continuous_sin.continuousWithinAt
  have heq : EqOn G (fun s => y s * Real.sin s) (Icc 0 b) := by
    refine solution_unique hθ hβ hb0.le hbπ (hG.cont.mono (Icc_subset_Icc_right hbπ)) cH
      (fun ψ hψ => hG.hasDerivAt ⟨hψ.1, hψ.2.trans_le hbπ⟩) (fun ψ hψ => ?_)
      (left_mem_Icc.2 hb0.le) (by simp [hG.zero])
    have hs := hsin ψ ⟨hψ.1, hψ.2.le.trans hbT⟩
    refine (hy.ode ψ ⟨hψ.1, hψ.2.trans_le hbψ⟩).congr_deriv ?_
    rw [rate, mul_div_cancel_right₀ _ hs.ne']
  have hangle : ψ' = ψT := by
    rcases lt_trichotomy ψ' ψT with h | h | h
    · exfalso
      have hb : b = ψ' := min_eq_left h.le
      have h1 := heq (right_mem_Icc.2 hb0.le)
      simp only [hb, hy.reaches] at h1
      have h2 := hG.lt ψ' ⟨hy.pos, h⟩
      rw [h1, one_div_mul_eq_div] at h2
      exact lt_irrefl _ h2
    · exact h
    · exfalso
      have hb : b = ψT := min_eq_right h.le
      have h1 := heq (right_mem_Icc.2 hb0.le)
      simp only [hb, hG.at_end] at h1
      have hs := hsin ψT ⟨hTpos, le_rfl⟩
      refine hy.first ψT ⟨hTpos, h⟩ ?_
      refine mul_right_cancel₀ hs.ne' ?_
      rw [← h1]
      ring
  refine ⟨hangle, fun ψ hψ => ?_⟩
  have hb : b = ψ' := min_eq_left hangle.le
  have hs := hsin ψ ⟨hψ.1, hψ.2.trans hangle.le⟩
  have h1 := heq (x := ψ) ⟨hψ.1.le, hb ▸ hψ.2⟩
  change y ψ = G ψ / Real.sin ψ
  rw [h1, mul_div_cancel_right₀ _ hs.ne']

theorem IsProfile.endAngle_eq {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : endAngle θ β = ψT := by
  have h1 : {ψ | ∃ y, IsWeight θ β ψ y} = {ψT} := by
    ext ψ
    constructor
    · rintro ⟨y, hy⟩
      exact (hy.unique hθ hβ hG).1
    · rintro rfl
      exact ⟨_, hG.isWeight hθ hβ⟩
  rw [endAngle, h1, csInf_singleton]

/-- The constant of the law is `2 / G(ψT)`. -/
theorem IsProfile.massConstant_eq {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : massConstant θ β = 2 / G ψT := by
  have hs : 0 < Real.sin ψT := Real.sin_pos_of_mem_Ioo ⟨hG.angle_pos, hG.lt_pi⟩
  rw [massConstant, hG.endAngle_eq hθ hβ, hG.at_end]
  field_simp

/-- `G` does not fall, and `G(ψT)` is its largest value. -/
theorem IsProfile.monotoneOn {θ β ψT : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) : MonotoneOn G (Icc 0 Real.pi) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hG.cont ?_ ?_ <;> rw [interior_Icc]
  · exact fun ψ hψ => (hG.hasDerivAt hψ).differentiableAt.differentiableWithinAt
  · intro ψ hψ
    rw [(hG.hasDerivAt hψ).deriv]
    exact rate_nonneg hθ hβ (Ioo_subset_Icc_self hψ) _

theorem IsProfile.le_end {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hψ : ψ ∈ Icc 0 Real.pi) : G ψ ≤ G ψT := by
  rcases le_total ψ ψT with h | h
  · exact hG.monotoneOn hθ hβ hψ ⟨hG.angle_pos.le, hG.lt_pi.le⟩ h
  · exact (hG.const ψ ⟨h, hψ.2⟩).le

/-- `G(ψ) ≤ (1 - cos ψ) / (θ (1 + β))`. -/
theorem IsProfile.le_one_sub_cos {θ β ψT ψ : ℝ} {G : ℝ → ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hG : IsProfile θ β ψT G) (hψ : ψ ∈ Icc 0 Real.pi) :
    G ψ ≤ (1 - Real.cos ψ) / (θ * (1 + β)) := by
  exact hG.one_sub_cos_bound hθ hβ hψ

theorem massConstant_pos {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) : 0 < massConstant θ β := by
  obtain ⟨ψT, G, hG⟩ := exists_isProfile hθ hβ
  rw [hG.massConstant_eq hθ hβ]
  exact div_pos two_pos (hG.pos ψT ⟨hG.angle_pos, hG.lt_pi.le⟩)

end HillasLimit
