-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Defs.Main
public import HillasLimit.Proofs.Calculus

/-!
# Energy, momentum and velocity of a particle
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {q c m : ℝ} {p v : Space}

/-- The kinetic energy as a function of the momentum alone, for `m ≥ 0`. -/
noncomputable def energyOf (c m : ℝ) (p : Space) : ℝ :=
  √((‖p‖ * c) ^ 2 + (m * c ^ 2) ^ 2) - m * c ^ 2

private theorem gamma_facts (hc : 0 < c) (hv : ‖v‖ < c) :
    1 ≤ lorentzFactor c v ∧ lorentzFactor c v ^ 2 * (c ^ 2 - ‖v‖ ^ 2) = c ^ 2 := by
  have h1 : ‖v‖ ^ 2 < c ^ 2 := by
    have := norm_nonneg v
    nlinarith
  have h2 : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact h1
  have h3 : √(1 - ‖v‖ ^ 2 / c ^ 2) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    have : 0 ≤ ‖v‖ ^ 2 / c ^ 2 := by positivity
    linarith
  have h4 : 0 < √(1 - ‖v‖ ^ 2 / c ^ 2) := Real.sqrt_pos.2 h2
  refine ⟨?_, ?_⟩
  · unfold lorentzFactor
    rw [le_div_iff₀ h4]
    linarith
  · unfold lorentzFactor
    rw [div_pow, one_pow, Real.sq_sqrt h2.le]
    have : c ^ 2 - ‖v‖ ^ 2 = c ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) := by field_simp
    rw [this]
    field_simp

/-- For `m > 0`: the size of the momentum and the total energy. -/
private theorem mass_facts (hc : 0 < c) (hm : 0 < m) (h : IsVelocity c m p v) :
    ‖v‖ < c ∧ 1 ≤ lorentzFactor c v ∧ lorentzFactor c v ^ 2 * (c ^ 2 - ‖v‖ ^ 2) = c ^ 2 ∧
      ‖p‖ = lorentzFactor c v * m * ‖v‖ ∧
      √((‖p‖ * c) ^ 2 + (m * c ^ 2) ^ 2) = lorentzFactor c v * m * c ^ 2 := by
  obtain ⟨hv, hp⟩ := h.1 hm
  obtain ⟨h1, h2⟩ := gamma_facts hc hv
  have h3 : ‖p‖ = lorentzFactor c v * m * ‖v‖ := by
    conv_lhs => rw [hp]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨hv, h1, h2, h3, ?_⟩
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), h3]
  linear_combination (-(m ^ 2 * c ^ 2)) * h2

theorem kineticEnergy_eq (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) :
    kineticEnergy c m p v = energyOf c m p := by
  unfold kineticEnergy energyOf
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    simp [Real.sqrt_sq (mul_nonneg (norm_nonneg p) hc.le)]
  · rw [if_neg h0.ne', (mass_facts hc h0 h).2.2.2.2]
    ring

theorem energyOf_nonneg (hc : 0 < c) (hm : 0 ≤ m) (p : Space) : 0 ≤ energyOf c m p := by
  unfold energyOf
  rw [sub_nonneg]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖p‖ * c)])

theorem energyOf_zero (hc : 0 < c) (hm : 0 ≤ m) : energyOf c m 0 = 0 := by
  unfold energyOf
  rw [norm_zero, zero_mul, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity), sub_self]

theorem energyOf_pos (hc : 0 < c) (hm : 0 ≤ m) (hp : p ≠ 0) : 0 < energyOf c m p := by
  unfold energyOf
  rw [sub_pos]
  refine Real.lt_sqrt_of_sq_lt ?_
  have : 0 < ‖p‖ * c := mul_pos (norm_pos_iff.2 hp) hc
  nlinarith [pow_pos this 2]

private theorem sqrt_sub_sqrt_le (a b M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a ^ 2 + M ^ 2) - √(b ^ 2 + M ^ 2) ≤ |a - b| := by
  rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt (show 0 ≤ b ^ 2 + M ^ 2 by positivity)
  have h2 : b ≤ √(b ^ 2 + M ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg M])
  have h3 := abs_nonneg (a - b)
  have h4 : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h3, sq_abs (a - b)]

theorem energyOf_lipschitz (hc : 0 < c) (hm : 0 ≤ m) :
    LipschitzWith (Real.toNNReal c) (energyOf c m) := by
  refine LipschitzWith.of_dist_le_mul fun p r => ?_
  rw [Real.coe_toNNReal _ hc.le, Real.dist_eq, dist_eq_norm]
  have h (p r : Space) : energyOf c m p - energyOf c m r ≤ c * ‖p - r‖ := by
    unfold energyOf
    have h1 := sqrt_sub_sqrt_le (‖p‖ * c) (‖r‖ * c) (m * c ^ 2) (by positivity) (by positivity)
    have h2 : |‖p‖ * c - ‖r‖ * c| ≤ c * ‖p - r‖ := by
      rw [← sub_mul, abs_mul, abs_of_pos hc, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p r) hc.le
    linarith
  rw [abs_le]
  refine ⟨?_, h p r⟩
  have := h r p
  rw [norm_sub_rev] at this
  linarith

/-- The velocity has the direction of the momentum: `v = c² p / √((|p| c)² + (m c²)²)`. -/
private theorem velocity_formula (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) (hp : p ≠ 0) :
    v = (c ^ 2 / √((‖p‖ * c) ^ 2 + (m * c ^ 2) ^ 2)) • p := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    rw [(h.2 rfl).2 hp, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
    congr 1
    field_simp
  · obtain ⟨-, h1, -, -, h5⟩ := mass_facts hc h0 h
    rw [h5]
    conv_rhs => rw [(h.1 h0).2]
    rw [smul_smul]
    have : c ^ 2 / (lorentzFactor c v * m * c ^ 2) * (lorentzFactor c v * m) = 1 := by
      have : 0 < lorentzFactor c v := by linarith
      field_simp
    rw [this, one_smul]

/-- The energy grows by force times velocity. -/
theorem energyOf_hasDerivAt (hc : 0 < c) (hm : 0 ≤ m) {P : ℝ → Space} {P' : Space} {t : ℝ}
    (hv : IsVelocity c m (P t) v) (hp : P t ≠ 0) (hP : HasDerivAt P P' t) :
    HasDerivAt (fun r => energyOf c m (P r)) ⟪v, P'⟫ t := by
  have hp0 : 0 < ‖P t‖ := norm_pos_iff.2 hp
  have h1 : HasDerivAt (fun r => ‖P r‖ ^ 2) (2 * ⟪P t, P'⟫) t := hP.norm_sq
  have h2 : HasDerivAt (fun r => (‖P r‖ * c) ^ 2 + (m * c ^ 2) ^ 2) (2 * ⟪P t, P'⟫ * c ^ 2) t := by
    have := (h1.mul_const (c ^ 2)).add_const ((m * c ^ 2) ^ 2)
    simpa only [mul_pow] using this
  have h3 := (h2.sqrt (by positivity)).sub_const (m * c ^ 2)
  refine h3.congr_deriv ?_
  conv_rhs => rw [velocity_formula hc hm hv hp]
  rw [real_inner_smul_left]
  field_simp

theorem norm_velocity_le (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) : ‖v‖ ≤ c := by
  rcases hm.eq_or_lt with h0 | h0
  · exact (h.2 h0.symm).1.le
  · exact (h.1 h0).1.le

theorem velocity_pos (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) (hp : p ≠ 0) : 0 < ‖v‖ := by
  rw [norm_pos_iff, velocity_formula hc hm h hp]
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have : c ^ 2 / √((‖p‖ * c) ^ 2 + (m * c ^ 2) ^ 2) ≠ 0 := by positivity
  exact smul_ne_zero this hp

/-- The velocity has the direction of the momentum. -/
theorem velocity_eq (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) (hp : p ≠ 0) :
    v = ‖v‖ • (‖p‖⁻¹ • p) := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h1 := velocity_formula hc hm h hp
  have h2 : ‖v‖ = c ^ 2 / √((‖p‖ * c) ^ 2 + (m * c ^ 2) ^ 2) * ‖p‖ := by
    conv_lhs => rw [h1]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [h2, smul_smul, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one]
  exact h1

/-- `W ≤ θ p v` with `θ = γ₁ / (γ₁ + 1)` if `γ ≤ γ₁` (Remark (e)). -/
theorem kineticEnergy_le_mul (hc : 0 < c) (hm : 0 < m) (h : IsVelocity c m p v) {γ₁ : ℝ}
    (hγ : lorentzFactor c v ≤ γ₁) :
    kineticEnergy c m p v ≤ γ₁ / (γ₁ + 1) * (‖p‖ * ‖v‖) := by
  obtain ⟨hv, h1, h2, h3, -⟩ := mass_facts hc hm h
  unfold kineticEnergy
  rw [if_neg hm.ne', h3]
  set g := lorentzFactor c v
  have h4 : g ^ 2 * ‖v‖ ^ 2 = (g ^ 2 - 1) * c ^ 2 := by linarith
  have h5 : γ₁ / (γ₁ + 1) * (g * m * ‖v‖ * ‖v‖) = γ₁ / (γ₁ + 1) * (m * ((g ^ 2 - 1) * c ^ 2) / g) := by
    rw [← h4]
    field_simp
  rw [h5]
  have h6 : (g - 1) * m * c ^ 2 = g / (g + 1) * (m * ((g ^ 2 - 1) * c ^ 2) / g) := by
    field_simp
    ring
  rw [h6]
  have h7 : g / (g + 1) ≤ γ₁ / (γ₁ + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine mul_le_mul_of_nonneg_right h7 ?_
  have : 0 ≤ g ^ 2 - 1 := by nlinarith
  positivity

/-- `W ≤ p v`. -/
theorem kineticEnergy_le (hc : 0 < c) (hm : 0 ≤ m) (h : IsVelocity c m p v) :
    kineticEnergy c m p v ≤ ‖p‖ * ‖v‖ := by
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    simp [kineticEnergy, (h.2 rfl).1]
  · refine (kineticEnergy_le_mul hc h0 h le_rfl).trans ?_
    have h1 := (mass_facts hc h0 h).2.1
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by linarith)]
    linarith

/-- The velocity as a function of the momentum. -/
noncomputable def velocityOf (c m : ℝ) (p : Space) : Space :=
  (c / √(‖p‖ ^ 2 + (m * c) ^ 2)) • p

theorem isVelocity_velocityOf_of_pos (hc : 0 < c) (hm : 0 < m) (p : Space) :
    IsVelocity c m p (velocityOf c m p) := by
  refine ⟨fun _ => ?_, fun h => absurd h hm.ne'⟩
  have hr : 0 < ‖p‖ ^ 2 + (m * c) ^ 2 := by positivity
  set r := √(‖p‖ ^ 2 + (m * c) ^ 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hr2 : r ^ 2 = ‖p‖ ^ 2 + (m * c) ^ 2 := Real.sq_sqrt hr.le
  have hn : ‖velocityOf c m p‖ = c / r * ‖p‖ := by
    rw [velocityOf, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hlt : ‖p‖ < r := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < (m * c) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [hn, div_mul_eq_mul_div, div_lt_iff₀ hr0]
    exact mul_lt_mul_of_pos_left hlt hc
  · have h1 : 1 - ‖velocityOf c m p‖ ^ 2 / c ^ 2 = (m * c / r) ^ 2 := by
      rw [hn]
      field_simp
      linarith
    have h2 : lorentzFactor c (velocityOf c m p) = r / (m * c) := by
      rw [lorentzFactor, h1, Real.sqrt_sq (by positivity), one_div_div]
    rw [h2, velocityOf, ← hrdef, smul_smul]
    have : r / (m * c) * m * (c / r) = 1 := by field_simp
    rw [this, one_smul]

theorem isVelocity_velocityOf (hc : 0 < c) (hm : 0 ≤ m) (hp : p ≠ 0) :
    IsVelocity c m p (velocityOf c m p) := by
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
    have h1 : velocityOf c 0 p = (c / ‖p‖) • p := by
      rw [velocityOf, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hp0.le]
    refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨?_, fun _ => h1⟩⟩
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp0.ne']
  · exact isVelocity_velocityOf_of_pos hc h0 p

private theorem cross_coord (u w : Space) :
    cross u w 0 = u 1 * w 2 - u 2 * w 1 ∧ cross u w 1 = u 2 * w 0 - u 0 * w 2 ∧
      cross u w 2 = u 0 * w 1 - u 1 * w 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross, crossProduct]

private theorem inner_coord (u w : Space) : ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Lagrange's identity. -/
theorem norm_cross_sq (u w : Space) : ‖cross u w‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := cross_coord u w
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_coord, inner_coord, inner_coord, inner_coord, h0, h1, h2]
  ring

/-- The size of a vector product. -/
theorem norm_cross_le (u w : Space) : ‖cross u w‖ ≤ ‖u‖ * ‖w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_cross_sq, mul_pow]
  nlinarith [sq_nonneg ⟪u, w⟫]

theorem inner_cross_self (u w : Space) : ⟪u, cross u w⟫ = 0 := by
  obtain ⟨h0, h1, h2⟩ := cross_coord u w
  rw [inner_coord, h0, h1, h2]
  ring

/-- `u × (v × w) = v (u · w) - w (u · v)`. -/
theorem cross_cross (u v w : Space) : cross u (cross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  obtain ⟨h0, h1, h2⟩ := cross_coord u (cross v w)
  obtain ⟨k0, k1, k2⟩ := cross_coord v w
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, k1, k2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_coord]
    ring
  · simp only [Fin.mk_one, Fin.isValue, h1, k0, k2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_coord]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, h2, k0, k1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_coord]
    ring

theorem cross_anticomm (u w : Space) : cross u w = -cross w u := by
  obtain ⟨h0, h1, h2⟩ := cross_coord u w
  obtain ⟨k0, k1, k2⟩ := cross_coord w u
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, k0, PiLp.neg_apply]
    ring
  · simp only [Fin.mk_one, Fin.isValue, h1, k1, PiLp.neg_apply]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, h2, k2, PiLp.neg_apply]
    ring

theorem cross_add_left (u v w : Space) : cross (u + v) w = cross u w + cross v w := by
  simp [cross, map_add]

theorem cross_smul_left (k : ℝ) (u w : Space) : cross (k • u) w = k • cross u w := by
  simp [cross, map_smul]

theorem cross_smul_right (k : ℝ) (u w : Space) : cross u (k • w) = k • cross u w := by
  simp [cross, map_smul]

theorem cross_zero_right (u : Space) : cross u 0 = 0 := by
  simp [cross]

end HillasLimit
