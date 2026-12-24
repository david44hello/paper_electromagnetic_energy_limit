-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Kinematics
public import HillasLimit.Proofs.SmallStart
public import HillasLimit.Proofs.ProfileParam

/-!
# The limit for a particle

Theorem 2.2, Remark (e), Corollary 2.3, Corollary 2.6 and the first part of Corollary 2.9 follow from the results
on paths. Between two moments the momentum may vanish: then the last such moment is the beginning
(step 7 in the proof of Theorem 2.2).
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {q c m B₀ E₀ R t₀ t₁ θ : ℝ} {E B : Space → ℝ → Space} {lam : ℝ → ℝ} {x p v : ℝ → Space}

theorem StaysWithin.dist_le (region : StaysWithin R x t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, ∀ r ∈ Icc t₀ t₁, dist (x t) (x r) ≤ 2 * R := by
  obtain ⟨Ω, h1, h2⟩ := region
  exact fun t ht r hr => h1 _ (h2 t ht) _ (h2 r hr)

theorem StaysWithin.mono (region : StaysWithin R x t₀ t₁) {r₀ r₁ : ℝ} (h0 : t₀ ≤ r₀) (h1 : r₁ ≤ t₁) :
    StaysWithin R x r₀ r₁ := by
  obtain ⟨Ω, h, h'⟩ := region
  exact ⟨Ω, h, fun t ht => h' t ⟨h0.trans ht.1, ht.2.trans h1⟩⟩

theorem FieldsBounded.mono (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) {r₀ r₁ : ℝ} (h0 : t₀ ≤ r₀)
    (h1 : r₁ ≤ t₁) : FieldsBounded E₀ B₀ E B x r₀ r₁ := by
  filter_upwards [fields] with t ht h using ht ⟨h0.trans h.1, h.2.trans h1⟩

theorem IsMotion.kineticEnergy_nonneg (hc : 0 < c) (hm : 0 ≤ m)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    0 ≤ kineticEnergy c m (p t) (v t) := by
  rw [kineticEnergy_eq hc hm (motion.velocity t ht)]
  exact energyOf_nonneg hc hm _

theorem StaysWithin.radius_nonneg (region : StaysWithin R x t₀ t₁) (ht : t₀ ≤ t₁) : 0 ≤ R := by
  have := region.dist_le t₀ (left_mem_Icc.2 ht) t₀ (left_mem_Icc.2 ht)
  rw [dist_self] at this
  linarith

/-- The limit for a motion that never stops, with a constant `θ` such that `W ≤ θ p v`. -/
theorem IsMotion.limit_of_ne (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (hθ : 0 < θ) (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (region : StaysWithin R x t₀ t₁) (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (hp : ∀ t ∈ Icc t₀ t₁, p t ≠ 0)
    (hW : ∀ t ∈ Icc t₀ t₁, kineticEnergy c m (p t) (v t) ≤ θ * (‖p t‖ * ‖v t‖)) :
    kineticEnergy c m (p t₁) (v t₁) ≤ kineticEnergy c m (p t₀) (v t₀) +
      massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R) :=
  (motion.isPath hq hc hm hB hE hθ ht fields hp hW).limit hθ (by positivity) (by positivity)
    region.dist_le

/-- Step 7: if the particle was at rest, the limit holds for the energy itself. -/
theorem IsMotion.limit_of_rest (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (hθ : 0 < θ) (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (region : StaysWithin R x t₀ t₁) (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, kineticEnergy c m (p t) (v t) ≤ θ * (‖p t‖ * ‖v t‖))
    (rest : ∃ t ∈ Icc t₀ t₁, p t = 0) :
    kineticEnergy c m (p t₁) (v t₁) ≤ massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  have hβ : 0 < E₀ / (c * B₀) := by positivity
  have hR := region.radius_nonneg ht
  have hK := massConstant_pos hθ hβ
  have hcont : ContinuousOn p (Icc t₀ t₁) := by
    have := motion.momentum_ac.continuousOn
    rwa [uIcc_of_le ht] at this
  -- the last moment of rest
  have hcomp : IsCompact (Icc t₀ t₁ ∩ p ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨r, ⟨hr, hr0⟩, hmax⟩ := hcomp.exists_isGreatest (by
    obtain ⟨t, h1, h2⟩ := rest
    exact ⟨t, h1, h2⟩)
  have hr0' : p r = 0 := hr0
  have zero_energy : kineticEnergy c m (p r) (v r) = 0 := by
    rw [kineticEnergy_eq hc hm (motion.velocity r hr), hr0', energyOf_zero hc hm]
  rcases hr.2.eq_or_lt with h | h
  · rw [← h, zero_energy]
    positivity
  -- from every later moment the limit holds, and the energy there tends to zero
  have hEc : ContinuousOn (fun t => kineticEnergy c m (p t) (v t)) (Icc t₀ t₁) := by
    have := (motion.energy_ac hc hm ht).continuousOn
    rwa [uIcc_of_le ht] at this
  have hlim : Tendsto (fun t => kineticEnergy c m (p t) (v t) +
      massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R)) (𝓝[Ioo r t₁] r)
      (𝓝 (0 + massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R))) := by
    refine Tendsto.add_const _ ?_
    have h1 : Tendsto (fun t => kineticEnergy c m (p t) (v t)) (𝓝[Ioo r t₁] r)
        (𝓝 (kineticEnergy c m (p r) (v r))) :=
      (hEc r hr).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hr.1 le_rfl) :
        Ioo r t₁ ⊆ Icc t₀ t₁)
    rwa [zero_energy] at h1
  have : (𝓝[Ioo r t₁] r).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h.ne]
    exact left_mem_Icc.2 h.le
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : t₀ ≤ s := hr.1.trans hs.1.le
  refine (motion.mono hs0 hs.2.le le_rfl).limit_of_ne hq hc hm hB hE hθ hs.2.le
    (region.mono hs0 le_rfl) (fields.mono hs0 le_rfl) (fun t htm hpt => ?_)
    (fun t htm => hW t ⟨hs0.trans htm.1, htm.2⟩)
  have := hmax ⟨⟨hs0.trans htm.1, htm.2⟩, hpt⟩
  linarith [hs.1, htm.1]

/-- Theorem 2.2 and Remark (e) together. -/
theorem IsMotion.limit (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (hθ : 0 < θ) (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (region : StaysWithin R x t₀ t₁) (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (hW : ∀ t ∈ Icc t₀ t₁, kineticEnergy c m (p t) (v t) ≤ θ * (‖p t‖ * ‖v t‖)) :
    kineticEnergy c m (p t₁) (v t₁) ≤ kineticEnergy c m (p t₀) (v t₀) +
        massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R) ∧
      ((∃ t ∈ Icc t₀ t₁, p t = 0) →
        kineticEnergy c m (p t₁) (v t₁) ≤ massConstant θ (E₀ / (c * B₀)) * (q * c * B₀ * R)) := by
  refine ⟨?_, motion.limit_of_rest hq hc hm hB hE hθ ht region fields hW⟩
  by_cases rest : ∃ t ∈ Icc t₀ t₁, p t = 0
  · have := motion.limit_of_rest hq hc hm hB hE hθ ht region fields hW rest
    have := motion.kineticEnergy_nonneg hc hm (left_mem_Icc.2 ht)
    linarith
  · push Not at rest
    exact motion.limit_of_ne hq hc hm hB hE hθ ht region fields rest hW

/-- The Lorentz factor of a particle with a rest mass is at least `1`. -/
theorem IsMotion.one_le_lorentzFactor (hc : 0 < c) (hm : 0 < m)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    1 ≤ lorentzFactor c (v t) := by
  have h1 := motion.kineticEnergy_nonneg hc hm.le ht
  rw [kineticEnergy, if_neg hm.ne', mul_assoc] at h1
  have h2 := nonneg_of_mul_nonneg_left h1 (show 0 < m * c ^ 2 by positivity)
  linarith

/-- `W ≤ p v` at every time. -/
theorem IsMotion.kineticEnergy_le_one (hc : 0 < c) (hm : 0 ≤ m)
    (motion : IsMotion q c m E B lam x p v t₀ t₁) :
    ∀ t ∈ Icc t₀ t₁, kineticEnergy c m (p t) (v t) ≤ 1 * (‖p t‖ * ‖v t‖) := fun t ht => by
  rw [one_mul]
  exact kineticEnergy_le hc hm (motion.velocity t ht)

/-- The path as a path in the sense of `IsPath`, for `θ = 1`. -/
theorem IsMotion.isPath_one (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) (hp : ∀ t ∈ Icc t₀ t₁, p t ≠ 0) :
    IsPath 1 (E₀ / (c * B₀)) (q * c * B₀) x (fun t => ‖p t‖⁻¹ • p t)
      (fun t => kineticEnergy c m (p t) (v t)) (fun t => ‖v t‖) t₀ t₁ :=
  motion.isPath hq hc hm hB hE one_pos ht fields hp (motion.kineticEnergy_le_one hc hm)

/-- Corollary 2.3, with `4 √2 R` in place of `6 R`. -/
theorem IsMotion.limit_of_long (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁) (long : 4 * √2 * R < ∫ t in t₀..t₁, ‖v t‖) :
    kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  by_cases rest : ∃ t ∈ Icc t₀ t₁, p t = 0
  · exact motion.limit_of_rest hq hc hm hB hE one_pos ht region fields
      (motion.kineticEnergy_le_one hc hm) rest
  · push Not at rest
    have hβ : 0 < E₀ / (c * B₀) := by positivity
    have hA : 0 ≤ q * c * B₀ := by positivity
    have h := (motion.isPath_one hq hc hm hB hE ht fields rest).limit_of_long one_pos hβ hA
      region.dist_le long
    exact h

/-- Corollary 2.6, the first two conditions. -/
theorem IsMotion.limit_of_small (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (lower : 1 + 2 * (E₀ / (c * B₀)) ≤ limitConstant (E₀ / (c * B₀)))
    (small : kineticEnergy c m (p t₀) (v t₀) ≤ 3 / 4 * (q * c * B₀ * R) / (1 + E₀ / (c * B₀)) ^ 2 ∨
      E₀ / (c * B₀) ≤ 1 ∧ kineticEnergy c m (p t₀) (v t₀) ≤ q * c * B₀ * R / 5) :
    kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  by_cases rest : ∃ t ∈ Icc t₀ t₁, p t = 0
  · exact motion.limit_of_rest hq hc hm hB hE one_pos ht region fields
      (motion.kineticEnergy_le_one hc hm) rest
  push Not at rest
  have positive : ∀ t ∈ Icc t₀ t₁, 0 < kineticEnergy c m (p t) (v t) := fun t h => by
    rw [kineticEnergy_eq hc hm (motion.velocity t h)]
    exact energyOf_pos hc hm (rest t h)
  have hR : 0 < R := by
    rcases (region.radius_nonneg ht).eq_or_lt with h | h
    · have h0 := positive t₀ (left_mem_Icc.2 ht)
      subst h
      rcases small with h1 | h1
      · simp at h1
        linarith
      · have := h1.2
        simp at this
        linarith
    · exact h
  have hβ : 0 < E₀ / (c * B₀) := by positivity
  have hA : 0 < q * c * B₀ := by positivity
  have h := (motion.isPath_one hq hc hm hB hE ht fields rest).limit_of_small hβ hA hR positive
    (fun t h => velocity_pos hc hm (motion.velocity t h) (rest t h)) region.dist_le lower small
  exact h

/-- Corollary 2.6, the third condition: raise the bounds `B` and `E` by the same factor. -/
theorem IsMotion.limit_of_small_part (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hB : 0 < B₀) (hE : 0 < E₀)
    (ht : t₀ ≤ t₁) (motion : IsMotion q c m E B lam x p v t₀ t₁) (region : StaysWithin R x t₀ t₁)
    (fields : FieldsBounded E₀ B₀ E B x t₀ t₁)
    (lower : 1 + 2 * (E₀ / (c * B₀)) ≤ limitConstant (E₀ / (c * B₀)))
    (upper : limitConstant (E₀ / (c * B₀)) < 4) (h1 : E₀ / (c * B₀) ≤ 1)
    (small : kineticEnergy c m (p t₀) (v t₀) ≤ 5 / 100 * kineticEnergy c m (p t₁) (v t₁)) :
    kineticEnergy c m (p t₁) (v t₁) ≤ limitConstant (E₀ / (c * B₀)) * (q * c * B₀ * R) := by
  have hβ : 0 < E₀ / (c * B₀) := by positivity
  have hR := region.radius_nonneg ht
  have hK : 0 < limitConstant (E₀ / (c * B₀)) := by linarith
  set K := limitConstant (E₀ / (c * B₀)) with hKdef
  have hW0 := motion.kineticEnergy_nonneg hc hm (left_mem_Icc.2 ht)
  by_contra hlt
  push Not at hlt
  rcases hR.eq_or_lt with h | hR0
  · -- a point cannot hold a particle with a small part of a positive energy at the start
    have h2 := (motion.limit hq hc hm hB hE one_pos ht region fields
      (motion.kineticEnergy_le_one hc hm)).1
    rw [← h] at h2 hlt
    simp only [mul_zero] at h2 hlt
    linarith
  -- the factor `k > 1` with `K q c (k B) R` between `W(t₁)/(20/19)...` and `W(t₁)`
  have hpos : 0 < K * (q * c * B₀ * R) := by positivity
  set W₁ := kineticEnergy c m (p t₁) (v t₁) with hW1
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k : ℝ, 1 < k ∧ k * (K * (q * c * B₀ * R)) < W₁ ∧
      K / 4 * W₁ ≤ k * (K * (q * c * B₀ * R)) := by
    have h3 : max 1 (K / 4 * (W₁ / (K * (q * c * B₀ * R)))) < W₁ / (K * (q * c * B₀ * R)) := by
      have h4 : 1 < W₁ / (K * (q * c * B₀ * R)) := by rwa [one_lt_div hpos]
      refine max_lt h4 ?_
      have : K / 4 < 1 := by linarith
      nlinarith
    obtain ⟨k, hk1, hk2⟩ := exists_between h3
    refine ⟨k, (le_max_left _ _).trans_lt hk1, by rwa [lt_div_iff₀ hpos] at hk2, ?_⟩
    have h5 := (le_max_right _ _).trans_lt hk1
    rw [← mul_div_assoc, div_lt_iff₀ hpos] at h5
    exact h5.le
  have hk : 0 < k := by linarith
  have hratio : k * E₀ / (c * (k * B₀)) = E₀ / (c * B₀) := by field_simp
  have fields' : FieldsBounded (k * E₀) (k * B₀) E B x t₀ t₁ := by
    filter_upwards [fields] with t h h'
    obtain ⟨h2, h3⟩ := h h'
    exact ⟨h2.trans (by nlinarith), h3.trans (by nlinarith)⟩
  have h6 := motion.limit_of_small hq hc hm (mul_pos hk hB) (mul_pos hk hE) ht region fields'
    (by rw [hratio]; exact lower) (Or.inr ⟨by rw [hratio]; exact h1, by
      have h7 : K * (W₁ / 4) ≤ K * (k * (q * c * B₀ * R)) := by linarith
      have h8 := le_of_mul_le_mul_left h7 hK
      have h9 : q * c * (k * B₀) * R = k * (q * c * B₀ * R) := by ring
      rw [h9]
      linarith⟩)
  rw [hratio, ← hKdef] at h6
  have h9 : K * (q * c * (k * B₀) * R) = k * (K * (q * c * B₀ * R)) := by ring
  rw [h9] at h6
  linarith

/-- The first part of Corollary 2.9: the energy for a moving observer. -/
theorem observedEnergy_le (hc : 0 < c) (hm : 0 ≤ m) {V P u : Space} (hV : ‖V‖ < c)
    (h : IsVelocity c m P u) :
    observedEnergy c V (m * c ^ 2 + kineticEnergy c m P u) P ≤
      lorentzFactor c V * (1 + ‖V‖ / c) * (m * c ^ 2 + kineticEnergy c m P u) := by
  have h1 : ‖P‖ * c ≤ m * c ^ 2 + kineticEnergy c m P u := by
    rw [kineticEnergy_eq hc hm h, energyOf]
    have : ‖P‖ * c ≤ √((‖P‖ * c) ^ 2 + (m * c ^ 2) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (m * c ^ 2)])
    linarith
  have h2 : 0 ≤ lorentzFactor c V := by
    unfold lorentzFactor
    positivity
  unfold observedEnergy
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h2
  have h3 := real_inner_le_norm V P
  have h4 : ‖V‖ * ‖P‖ ≤ ‖V‖ / c * (m * c ^ 2 + kineticEnergy c m P u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg V)
  linarith

end HillasLimit
