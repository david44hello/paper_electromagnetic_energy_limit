-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Energy

/-!
# Flight along a line in a uniform electric field
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

/-- A particle that flies along a line with the direction `u`, driven by the uniform field `E₀ u`. The
position is `f`, the momentum `P₀ + q E₀ t`, and the speed is `f'`. -/
theorem isMotion_line {q c m E₀ P₀ T : ℝ} {f f' : ℝ → ℝ} {a u : Space}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ContDiff ℝ 1 f)
    (hv : ∀ t ∈ Icc 0 T, IsVelocity c m ((P₀ + q * E₀ * t) • u) (f' t • u)) :
    IsMotion q c m (fun _ _ => E₀ • u) (fun _ _ => 0) (fun _ => 0) (fun t => a + f t • u)
      (fun t => (P₀ + q * E₀ * t) • u) (fun t => f' t • u) 0 T :=
  { velocity := hv
    drag_nonneg := fun _ _ => le_rfl
    position_ac := (contDiff_const.add (hf'.smul contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
    momentum_ac := by
      refine ContDiffOn.absolutelyContinuousOnInterval ?_
      fun_prop
    position_deriv := Eventually.of_forall fun t _ => ((hf t).smul_const u).const_add a
    momentum_deriv := by
      refine Eventually.of_forall fun t _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => P₀ + q * E₀ * t) (q * E₀) t := by
        simpa using ((hasDerivAt_id t).const_mul (q * E₀)).const_add P₀
      refine (h1.smul_const u).congr_deriv ?_
      rw [cross_zero_right, add_zero, zero_smul, sub_zero, smul_smul] }

/-- The theorem `theorem_2_7_reached` of `Paper/Main.lean`. -/
theorem theorem_2_7_reached' {q c m E₀ R : ℝ} (hq : 0 < q) (hc : 0 < c) (hm : 0 ≤ m) (hE : 0 < E₀)
    (hR : 0 < R) {a b : Space} (hab : dist a b = 2 * R) :
    ∃ (e : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧ ‖e‖ = E₀ ∧ (∃ k : ℝ, 0 < k ∧ e = k • (b - a)) ∧
      IsMotion q c m (fun _ _ => e) (fun _ _ => 0) (fun _ => 0) x p v 0 T ∧
      p 0 = 0 ∧ x 0 = a ∧ x T = b ∧ (∀ t ∈ Icc 0 T, x t ∈ segment ℝ a b) ∧
      kineticEnergy c m (p T) (v T) - kineticEnergy c m (p 0) (v 0) = 2 * q * E₀ * R := by
  have hd : ‖b - a‖ = 2 * R := by rw [← dist_eq_norm, dist_comm, hab]
  set u : Space := (2 * R)⁻¹ • (b - a) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, hd, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]
  have hbu : (2 * R) • u = b - a := by
    rw [hu, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hk : E₀ • u = (E₀ * (2 * R)⁻¹) • (b - a) := by rw [hu, smul_smul]
  have segment_of {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 * R) : a + y • u ∈ segment ℝ a b := by
    rw [segment_eq_image']
    refine ⟨y / (2 * R), ⟨by positivity, by rw [div_le_one (by positivity)]; exact h1⟩, ?_⟩
    simp only
    rw [← hbu, smul_smul, div_mul_cancel₀ _ (by positivity)]
  have hend : a + (2 * R) • u = b := by rw [hbu, add_sub_cancel]
  clear_value u
  rcases hm.eq_or_lt with h0 | h0
  · -- without rest mass
    subst h0
    have hT : 0 < 2 * R / c := by positivity
    have motion : IsMotion q c 0 (fun _ _ => E₀ • u) (fun _ _ => 0) (fun _ => 0)
        (fun t => a + (c * t) • u) (fun t => (0 + q * E₀ * t) • u) (fun _ => c • u) 0 (2 * R / c) := by
      refine isMotion_line (f' := fun _ => c) (fun t => by simpa using (hasDerivAt_id t).const_mul c)
        (by fun_prop) fun t ht => ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨?_, fun hp => ?_⟩⟩
      · rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hc.le]
      · have ht0 : 0 < t := by
          refine lt_of_le_of_ne ht.1 fun h => hp ?_
          rw [← h]
          simp
        have h1 : 0 < 0 + q * E₀ * t := by positivity
        rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg h1.le, smul_smul, div_mul_cancel₀ _ h1.ne']
    refine ⟨E₀ • u, _, _, _, 2 * R / c, hT.le, by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hE.le],
      ⟨_, by positivity, hk⟩, motion, by simp, by simp, ?_, fun t ht => ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hc.ne', hend]
    · refine segment_of (mul_nonneg hc.le ht.1) ?_
      have := mul_le_mul_of_nonneg_left ht.2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    · have h1 : 0 ≤ 0 + q * E₀ * (2 * R / c) := by positivity
      simp only [kineticEnergy, if_true, mul_zero, add_zero, zero_smul, norm_zero, zero_mul, sub_zero]
      rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg h1]
      field_simp
      ring
  · -- with a rest mass
    set M := m * c ^ 2 with hM
    have hM0 : 0 < M := by positivity
    set k := q * E₀ with hkdef
    have hk0 : 0 < k := by positivity
    set f : ℝ → ℝ := fun t => (√((k * t * c) ^ 2 + M ^ 2) - M) / k with hfdef
    have hpos (t : ℝ) : 0 < (k * t * c) ^ 2 + M ^ 2 := by positivity
    have hf (t : ℝ) : HasDerivAt f (k * t * c ^ 2 / √((k * t * c) ^ 2 + M ^ 2)) t := by
      have h1 : HasDerivAt (fun t : ℝ => (k * t * c) ^ 2 + M ^ 2) (2 * (k * t * c) * (k * c)) t := by
        have h2 : HasDerivAt (fun t : ℝ => k * t * c) (k * c) t := by
          simpa using ((hasDerivAt_id t).const_mul k).mul_const c
        simpa using (h2.pow 2).add_const (M ^ 2)
      refine (((h1.sqrt (hpos t).ne').sub_const M).div_const k).congr_deriv ?_
      field_simp
    have hf1 : ContDiff ℝ 1 f := by
      refine ContDiff.div_const (ContDiff.sub (ContDiff.sqrt (by fun_prop) fun t => (hpos t).ne')
        contDiff_const) k
    have hvel (t : ℝ) : IsVelocity c m ((0 + q * E₀ * t) • u)
        ((k * t * c ^ 2 / √((k * t * c) ^ 2 + M ^ 2)) • u) := by
      have h1 := isVelocity_velocityOf_of_pos hc h0 ((0 + q * E₀ * t) • u)
      have h2 : velocityOf c m ((0 + q * E₀ * t) • u) =
          (k * t * c ^ 2 / √((k * t * c) ^ 2 + M ^ 2)) • u := by
        rw [velocityOf, norm_smul, hu1, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, zero_add, ← hkdef]
        congr 1
        have h3 : √((k * t * c) ^ 2 + M ^ 2) = √((k * t) ^ 2 + (m * c) ^ 2) * c := by
          rw [show (k * t * c) ^ 2 + M ^ 2 = ((k * t) ^ 2 + (m * c) ^ 2) * c ^ 2 by rw [hM]; ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
        have h4 : 0 < √((k * t) ^ 2 + (m * c) ^ 2) := by positivity
        rw [h3]
        field_simp
      rwa [h2] at h1
    -- the time at which the particle has flown the distance `2 R`
    set D := (k * (2 * R) + M) ^ 2 - M ^ 2 with hD
    have hD0 : 0 < D := by
      have : 0 < k * (2 * R) := by positivity
      nlinarith
    set T := √D / (k * c) with hT
    have hT0 : 0 < T := by positivity
    have hTsq : (k * T * c) ^ 2 + M ^ 2 = (k * (2 * R) + M) ^ 2 := by
      have : k * T * c = √D := by rw [hT]; field_simp
      rw [this, Real.sq_sqrt hD0.le, hD]
      ring
    have hfT : f T = 2 * R := by
      simp only [hfdef]
      rw [hTsq, Real.sqrt_sq (by positivity)]
      field_simp
      ring
    have hf0 : f 0 = 0 := by
      simp only [hfdef]
      rw [mul_zero, zero_mul, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hM0.le, sub_self, zero_div]
    have hfmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
      simp only [hfdef]
      gcongr
    have motion : IsMotion q c m (fun _ _ => E₀ • u) (fun _ _ => 0) (fun _ => 0)
        (fun t => a + f t • u) (fun t => (0 + q * E₀ * t) • u)
        (fun t => (k * t * c ^ 2 / √((k * t * c) ^ 2 + M ^ 2)) • u) 0 T :=
      isMotion_line hf hf1 fun t _ => hvel t
    have energy (t : ℝ) : kineticEnergy c m ((0 + q * E₀ * t) • u)
        ((k * t * c ^ 2 / √((k * t * c) ^ 2 + M ^ 2)) • u) = k * f t := by
      rw [kineticEnergy_eq hc hm (hvel t), energyOf, norm_smul, hu1, mul_one, Real.norm_eq_abs, mul_pow,
        sq_abs, ← mul_pow, zero_add, ← hkdef, ← hM]
      simp only [hfdef]
      field_simp
    refine ⟨E₀ • u, _, _, _, T, hT0.le, by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hE.le],
      ⟨_, by positivity, hk⟩, motion, by simp, ?_, ?_, fun t ht => ?_, ?_⟩
    · simp only [hf0, zero_smul, add_zero]
    · simp only [hfT, hend]
    · refine segment_of ?_ ?_
      · rw [← hf0]
        exact hfmono le_rfl ht.1
      · rw [← hfT]
        exact hfmono ht.1 ht.2
    · rw [energy T, energy 0, hfT, hf0, hkdef]
      ring

/-- The theorem `theorem_2_8_diameter` of `Paper/Main.lean`. -/
theorem theorem_2_8_diameter' {q c E₀ R W₀ : ℝ} (hq : 0 < q) (hc : 0 < c) (hE : 0 < E₀) (hR : 0 < R)
    (hW : 0 < W₀) :
    ∃ (e : Space) (x p v : ℝ → Space) (T : ℝ), 0 ≤ T ∧ ‖e‖ = E₀ ∧
      IsMotion q c 0 (fun _ _ => e) (fun _ _ => 0) (fun _ => 0) x p v 0 T ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) ∧ kineticEnergy c 0 (p 0) (v 0) = W₀ ∧
      (∀ t ∈ Icc 0 T, kineticEnergy c 0 (p t) (v t) - W₀ = q * E₀ * c * t) ∧
      kineticEnergy c 0 (p T) (v T) - W₀ = 2 * q * E₀ * R := by
  set u : Space := EuclideanSpace.single 0 1 with hu
  have hu1 : ‖u‖ = 1 := by simp [hu]
  have hpos {t : ℝ} (ht : 0 ≤ t) : 0 < W₀ / c + q * E₀ * t := by positivity
  have hT : 0 < 2 * R / c := by positivity
  have motion : IsMotion q c 0 (fun _ _ => E₀ • u) (fun _ _ => 0) (fun _ => 0)
      (fun t => (-R) • u + (c * t) • u) (fun t => (W₀ / c + q * E₀ * t) • u) (fun _ => c • u) 0
      (2 * R / c) := by
    refine isMotion_line (f' := fun _ => c) (fun t => by simpa using (hasDerivAt_id t).const_mul c)
      (by fun_prop) fun t ht => ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨?_, fun _ => ?_⟩⟩
    · rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hc.le]
    · rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg (hpos ht.1).le, smul_smul,
        div_mul_cancel₀ _ (hpos ht.1).ne']
  have energy {t : ℝ} (ht : 0 ≤ t) : kineticEnergy c 0 ((W₀ / c + q * E₀ * t) • u) (c • u) - W₀ =
      q * E₀ * c * t := by
    rw [kineticEnergy, if_pos rfl, norm_smul, hu1, mul_one, Real.norm_of_nonneg (hpos ht).le]
    field_simp
    ring
  refine ⟨E₀ • u, _, _, _, 2 * R / c, hT.le, by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hE.le],
    motion, fun t ht => ?_, ?_, fun t ht => energy ht.1, ?_⟩
  · rw [← add_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_le]
    have h1 := mul_le_mul_of_nonneg_left ht.2 hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    have h2 := mul_nonneg hc.le ht.1
    constructor <;> linarith
  · have h1 := energy (t := 0) le_rfl
    have h2 : q * E₀ * c * 0 = 0 := mul_zero _
    linarith
  · rw [energy hT.le]
    field_simp

end HillasLimit
