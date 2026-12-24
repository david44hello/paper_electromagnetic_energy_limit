-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Flight

/-!
# Theorem 2.4, steps 5 and 6: the spiral and the wall
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private lemma hasDerivAt_exp_I_mul {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun t => Complex.exp (Complex.I * (θ t : ℂ)))
      (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ => (θ t : ℂ)) (θ' : ℂ) s := hθ.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (θ t : ℂ)) (Complex.I * (θ' : ℂ)) s :=
    h1.const_mul Complex.I
  have h3 := h2.cexp
  convert h3 using 1
  ring

private lemma norm_delta_add_I_ge_one {δ : ℝ} : 1 ≤ ‖(δ : ℂ) + Complex.I‖ := by
  have h : Complex.im ((δ : ℂ) + Complex.I) = 1 := by simp
  calc (1 : ℝ) = |Complex.im ((δ : ℂ) + Complex.I)| := by rw [h]; norm_num
    _ ≤ ‖(δ : ℂ) + Complex.I‖ := Complex.abs_im_le_norm _

private lemma delta_add_I_ne_zero {δ : ℝ} : (δ : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := @norm_delta_add_I_ge_one δ
  rw [h, norm_zero] at this
  linarith

/-- Slow growth on a spiral about a fixed centre: the electric field has the size `δ` and the direction
of flight. The energy grows from `p` to `W₁`, and the spiral ends at `z` with the direction `d`. It stays
within `W₁` of its centre `z + W₁ d i / (1 - i δ)`, that is, near the centre `z + i W₁ d` of the last
circle. -/
theorem exists_spiral {β δ p W₁ : ℝ} {z d : ℂ} (hδ : 0 < δ) (hδβ : δ ≤ β) (hp : 0 < p) (hp' : p ≤ W₁)
    (hd : ‖d‖ = 1) (l : ℝ) :
    ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (a : ℝ), IsFlight β X P ε r a l ∧ X l = z ∧ P l = W₁ * d ∧
      ‖P a‖ = p ∧ ∀ s ∈ Icc a l, ‖X s - (z + Complex.I * W₁ * d)‖ ≤ W₁ * (1 + δ) := by
  have hW1_pos : 0 < W₁ := lt_of_lt_of_le hp hp'
  let a : ℝ := l - (W₁ - p) / δ
  let W : ℝ → ℝ := fun s => W₁ + δ * (s - l)
  let Wc : ℝ → ℝ := fun s => max (W s) p
  let θ : ℝ → ℝ := fun s => Real.log (Wc s / W₁) / δ
  let n : ℝ → ℂ := fun s => d * Complex.exp (Complex.I * (θ s : ℂ))
  let P : ℝ → ℂ := fun s => (W s : ℂ) * n s
  let ε : ℝ → ℂ := fun s => (δ : ℂ) * n s
  let X : ℝ → ℂ := fun s => z + (P s - (W₁ : ℂ) * d) / ((δ : ℂ) + Complex.I)
  let r : ℝ → ℝ := fun _ => 1
  have hal : a ≤ l := by
    have : 0 ≤ (W₁ - p) / δ := div_nonneg (sub_nonneg.mpr hp') hδ.le
    linarith
  have hWa : W a = p := by
    dsimp [W, a]
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  have hWl : W l = W₁ := by dsimp [W]; ring
  have hW_ge_p : ∀ s ∈ Icc a l, p ≤ W s := by
    intro s hs
    rw [← hWa]
    dsimp [W]
    nlinarith [hs.1]
  have hW_le_W1 : ∀ s ∈ Icc a l, W s ≤ W₁ := by
    intro s hs
    rw [← hWl]
    dsimp [W]
    nlinarith [hs.2]
  have hW_pos : ∀ s ∈ Icc a l, 0 < W s := fun s hs => lt_of_lt_of_le hp (hW_ge_p s hs)
  have hWc_pos : ∀ s, 0 < Wc s := fun s => lt_of_lt_of_le hp (le_max_right _ _)
  have hWc_eq : ∀ s ∈ Icc a l, Wc s = W s := fun s hs => max_eq_left (hW_ge_p s hs)
  have hn_norm : ∀ s, ‖n s‖ = 1 := by
    intro s
    dsimp [n]
    rw [norm_mul, hd, norm_exp_I_mul_real, one_mul]
  have hθ_cont : Continuous θ := by
    have hWc_cont : Continuous Wc :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).max
        continuous_const
    have hdiv_cont : Continuous (fun s => Wc s / W₁) := hWc_cont.div_const W₁
    have hlog_cont : Continuous (fun s => Real.log (Wc s / W₁)) :=
      hdiv_cont.log (fun s => (div_pos (hWc_pos s) hW1_pos).ne')
    exact hlog_cont.div_const δ
  have hn_cont : Continuous n :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hθ_cont)))
  have hW_cont : Continuous W :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hP_cont : Continuous P := (Complex.continuous_ofReal.comp hW_cont).mul hn_cont
  have hε_cont : Continuous ε := continuous_const.mul hn_cont
  have hX_cont : Continuous X :=
    continuous_const.add ((hP_cont.sub continuous_const).div_const _)
  have hθl : θ l = 0 := by
    dsimp [θ]
    rw [hWc_eq l ⟨hal, le_refl l⟩, hWl, div_self hW1_pos.ne', Real.log_one, zero_div]
  have hnl : n l = d := by
    dsimp [n]
    rw [hθl]
    simp
  have hPl : P l = (W₁ : ℂ) * d := by
    dsimp [P]
    rw [hWl, hnl]
  have hXl : X l = z := by
    dsimp [X]
    rw [hPl, sub_self, zero_div, add_zero]
  have hPa_norm : ‖P a‖ = p := by
    dsimp [P]
    rw [norm_mul, hWa, Complex.norm_real, Real.norm_of_nonneg hp.le, hn_norm, mul_one]
  have hP_norm : ∀ s ∈ Icc a l, ‖P s‖ = W s := by
    intro s hs
    dsimp [P]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_pos s hs).le, hn_norm, mul_one]
  have hP_div_norm : ∀ s ∈ Icc a l, P s / ‖P s‖ = n s := by
    intro s hs
    rw [hP_norm s hs]
    dsimp [P]
    have hWs0 : (W s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos s hs).ne'
    exact mul_div_cancel_left₀ (n s) hWs0
  have hderiv : ∀ s ∈ Ioo a l,
      HasDerivAt X (r s * (P s / ‖P s‖)) s ∧
        HasDerivAt P (r s * (ε s + Complex.I * (P s / ‖P s‖))) s := by
    intro s hs
    have hs_Icc : s ∈ Icc a l := ⟨hs.1.le, hs.2.le⟩
    have hWs_pos : 0 < W s := hW_pos s hs_Icc
    have hW_deriv : HasDerivAt W δ s := by
      have h1 : HasDerivAt (fun t : ℝ => t - l) 1 s := (hasDerivAt_id s).sub_const l
      have h2 : HasDerivAt (fun t : ℝ => δ * (t - l)) (δ * 1) s := h1.const_mul δ
      simpa [W] using h2.const_add W₁
    let θ₀ : ℝ → ℝ := fun t => Real.log (W t / W₁) / δ
    have hθ₀_deriv : HasDerivAt θ₀ (1 / W s) s := by
      have hdiv : HasDerivAt (fun t => W t / W₁) (δ / W₁) s := hW_deriv.div_const W₁
      have hpos : W s / W₁ ≠ 0 := (div_pos hWs_pos hW1_pos).ne'
      have hlog : HasDerivAt (fun t => Real.log (W t / W₁)) ((δ / W₁) / (W s / W₁)) s :=
        hdiv.log hpos
      have hθ₀ : HasDerivAt θ₀ (((δ / W₁) / (W s / W₁)) / δ) s := hlog.div_const δ
      convert hθ₀ using 1
      have hδ0 : δ ≠ 0 := hδ.ne'
      have hW10 : W₁ ≠ 0 := hW1_pos.ne'
      have hWs0 : W s ≠ 0 := hWs_pos.ne'
      field_simp
    have hθ_eq_nhds : θ =ᶠ[𝓝 s] θ₀ := by
      have hmem : Ioo a l ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
      filter_upwards [hmem] with t ht
      dsimp [θ, θ₀]
      rw [hWc_eq t ⟨ht.1.le, ht.2.le⟩]
    have hθ_deriv : HasDerivAt θ (1 / W s) s := hθ₀_deriv.congr_of_eventuallyEq hθ_eq_nhds
    have hn_deriv : HasDerivAt n (Complex.I * ((1 / W s : ℝ) : ℂ) * n s) s := by
      have hexp := hasDerivAt_exp_I_mul hθ_deriv
      have hmul := hexp.const_mul d
      convert hmul using 1
      dsimp [n]
      ring
    have hWc_deriv : HasDerivAt (fun t => (W t : ℂ)) (δ : ℂ) s := hW_deriv.ofReal_comp
    have hP_deriv : HasDerivAt P (((δ : ℂ) + Complex.I) * n s) s := by
      have hmul := hWc_deriv.mul hn_deriv
      convert hmul using 1
      have hWs0 : (W s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWs_pos.ne'
      push_cast
      field_simp
    have hX_deriv : HasDerivAt X (n s) s := by
      have hsub := hP_deriv.sub_const ((W₁ : ℂ) * d)
      have hdiv := hsub.div_const ((δ : ℂ) + Complex.I)
      have hadd := hdiv.const_add z
      convert hadd using 1
      have hne : (δ : ℂ) + Complex.I ≠ 0 := delta_add_I_ne_zero
      field_simp
    rw [hP_div_norm s hs_Icc]
    dsimp [r, ε]
    refine ⟨?_, ?_⟩
    · simpa using hX_deriv
    · convert hP_deriv using 1
      ring
  have hbound : ∀ s ∈ Icc a l, ‖X s - (z + Complex.I * (W₁ : ℂ) * d)‖ ≤ W₁ * (1 + δ) := by
    intro s hs
    have hne : (δ : ℂ) + Complex.I ≠ 0 := delta_add_I_ne_zero
    have hge1 : 1 ≤ ‖(δ : ℂ) + Complex.I‖ := norm_delta_add_I_ge_one
    have hsimple : X s - (z + Complex.I * (W₁ : ℂ) * d) =
        (P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d) / ((δ : ℂ) + Complex.I) := by
      have h1 : X s - (z + Complex.I * (W₁ : ℂ) * d) =
          (P s - (W₁ : ℂ) * d) / ((δ : ℂ) + Complex.I) - Complex.I * (W₁ : ℂ) * d := by
        dsimp [X]
        ring
      rw [h1]
      apply mul_right_cancel₀ hne
      rw [sub_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
      linear_combination -(W₁ : ℂ) * d * Complex.I_mul_I
    rw [hsimple, norm_div]
    have hnum : ‖P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖ ≤ W₁ * (1 + δ) := by
      calc ‖P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖
          ≤ ‖P s‖ + ‖Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖ := norm_sub_le _ _
        _ = W s + δ * W₁ := by
            rw [hP_norm s hs]
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hδ.le,
              Real.norm_of_nonneg hW1_pos.le, hd, one_mul, mul_one]
        _ ≤ W₁ + δ * W₁ := by linarith [hW_le_W1 s hs]
        _ = W₁ * (1 + δ) := by ring
    calc ‖P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖ / ‖(δ : ℂ) + Complex.I‖
        ≤ ‖P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hge1
      _ = ‖P s - Complex.I * (δ : ℂ) * (W₁ : ℂ) * d‖ := div_one _
      _ ≤ W₁ * (1 + δ) := hnum
  refine ⟨X, P, ε, r, a, ?_, hXl, hPl, hPa_norm, hbound⟩
  refine {
    le := hal
    position_continuous := hX_cont.continuousOn
    momentum_continuous := hP_cont.continuousOn
    momentum_ne := fun s hs h0 => by
      have := hP_norm s hs
      rw [h0, norm_zero] at this
      linarith [hW_pos s hs]
    field_measurable := hε_cont.measurable
    field_le := fun s => by
      dsimp [ε]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, hn_norm, mul_one]
      exact hδβ
    speed_measurable := measurable_const
    speed_bounds := ⟨1, 1, zero_lt_one, fun _ => ⟨le_refl 1, le_refl 1⟩⟩
    equations := ⟨∅, countable_empty, fun s hs => hderiv s hs.1⟩
  }

/-- The wall: on a circle of radius `1` the energy grows from `1` to `W₀ < 1 + β`. The circle has the
centre `1`, and the flight ends at `0` with the direction `-i`. -/
theorem exists_wall {β W₀ : ℝ} (hβ : 0 < β) (h1 : 1 ≤ W₀) (h2 : W₀ < 1 + β) (l : ℝ) :
    ∃ (X P ε : ℝ → ℂ) (r : ℝ → ℝ) (a : ℝ), IsFlight β X P ε r a l ∧ X l = 0 ∧
      P l = -Complex.I * W₀ ∧ (∀ s ∈ Icc a l, ‖X s - 1‖ = 1) ∧
      ∃ d : ℂ, ‖d‖ = 1 ∧ P a = d ∧ X a + Complex.I * d = 1 := by
  have hratio_nonneg : 0 ≤ (W₀ - 1) / β := div_nonneg (sub_nonneg.mpr h1) hβ.le
  have hratio_lt_one : (W₀ - 1) / β < 1 := (div_lt_one hβ).mpr (by linarith)
  let g₀ : ℝ := Real.arcsin ((W₀ - 1) / β)
  have hg₀_nonneg : 0 ≤ g₀ := Real.arcsin_nonneg.mpr hratio_nonneg
  have hg₀_lt_pi2 : g₀ < Real.pi / 2 :=
    (Real.arcsin_lt_pi_div_two).mpr hratio_lt_one
  have hsin_g₀ : Real.sin g₀ = (W₀ - 1) / β :=
    Real.sin_arcsin (by linarith) hratio_lt_one.le
  let a : ℝ := l - g₀
  have hal : a ≤ l := by linarith
  let g : ℝ → ℝ := fun s => s - a
  let W : ℝ → ℝ := fun s => 1 + β * Real.sin (g s)
  let n : ℝ → ℂ := fun s => -Complex.I * Complex.exp (Complex.I * ((s - l : ℝ) : ℂ))
  let P : ℝ → ℂ := fun s => (W s : ℂ) * n s
  let ε : ℝ → ℂ := fun s => (β : ℂ) * Complex.exp (Complex.I * (g s : ℂ)) * n s
  let X : ℝ → ℂ := fun s => 1 - Complex.exp (Complex.I * ((s - l : ℝ) : ℂ))
  let r : ℝ → ℝ := fun _ => 1
  have hga : g a = 0 := by dsimp [g]; ring
  have hgl : g l = g₀ := by dsimp [g, a]; ring
  have hWa : W a = 1 := by dsimp [W]; rw [hga, Real.sin_zero, mul_zero, add_zero]
  have hWl : W l = W₀ := by
    dsimp [W]
    rw [hgl, hsin_g₀, mul_div_cancel₀ _ hβ.ne']
    ring
  have hW_ge_one : ∀ s ∈ Icc a l, 1 ≤ W s := by
    intro s hs
    have hgs0 : 0 ≤ g s := by dsimp [g]; linarith [hs.1]
    have hgs_pi : g s ≤ Real.pi := by
      have h1' : g s ≤ g₀ := by dsimp [g, a]; linarith [hs.2]
      linarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (g s) := Real.sin_nonneg_of_nonneg_of_le_pi hgs0 hgs_pi
    dsimp [W]
    nlinarith
  have hW_pos : ∀ s ∈ Icc a l, 0 < W s := fun s hs => lt_of_lt_of_le zero_lt_one (hW_ge_one s hs)
  have hn_norm : ∀ s, ‖n s‖ = 1 := by
    intro s
    dsimp [n]
    rw [norm_mul, norm_neg, Complex.norm_I, norm_exp_I_mul_real, one_mul]
  have hg_cont : Continuous g := continuous_id.sub continuous_const
  have hW_cont : Continuous W :=
    continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hg_cont))
  have hn_cont : Continuous n :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))))
  have hP_cont : Continuous P := (Complex.continuous_ofReal.comp hW_cont).mul hn_cont
  have hε_cont : Continuous ε :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont)))).mul hn_cont
  have hX_cont : Continuous X :=
    continuous_const.sub (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))))
  have hXl : X l = 0 := by
    dsimp [X]
    simp
  have hPl : P l = -Complex.I * (W₀ : ℂ) := by
    dsimp [P, n]
    rw [hWl]
    simp [mul_comm]
  have hX_circle : ∀ s ∈ Icc a l, ‖X s - 1‖ = 1 := by
    intro s _
    dsimp [X]
    have : 1 - Complex.exp (Complex.I * ((s - l : ℝ) : ℂ)) - 1 =
        -Complex.exp (Complex.I * ((s - l : ℝ) : ℂ)) := by ring
    rw [this, norm_neg, norm_exp_I_mul_real]
  have hPa : P a = n a := by
    dsimp [P]
    rw [hWa]
    simp
  have hXa_id : X a + Complex.I * n a = 1 := by
    dsimp [X, n]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -Complex.exp (Complex.I * ((a - l : ℝ) : ℂ)) * hI2
  have hP_norm : ∀ s ∈ Icc a l, ‖P s‖ = W s := by
    intro s hs
    dsimp [P]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_pos s hs).le, hn_norm, mul_one]
  have hP_div_norm : ∀ s ∈ Icc a l, P s / ‖P s‖ = n s := by
    intro s hs
    rw [hP_norm s hs]
    dsimp [P]
    have hWs0 : (W s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos s hs).ne'
    exact mul_div_cancel_left₀ (n s) hWs0
  have hderiv : ∀ s ∈ Ioo a l,
      HasDerivAt X (r s * (P s / ‖P s‖)) s ∧
        HasDerivAt P (r s * (ε s + Complex.I * (P s / ‖P s‖))) s := by
    intro s hs
    have hs_Icc : s ∈ Icc a l := ⟨hs.1.le, hs.2.le⟩
    have hsub_l : HasDerivAt (fun t : ℝ => t - l) 1 s := (hasDerivAt_id s).sub_const l
    have hexp_l := hasDerivAt_exp_I_mul hsub_l
    have hX_deriv : HasDerivAt X (n s) s := by
      have h1 := hexp_l.const_sub 1
      convert h1 using 1
      dsimp [n]
      ring
    have hn_deriv : HasDerivAt n (Complex.I * n s) s := by
      have h1 := hexp_l.const_mul (-Complex.I)
      convert h1 using 1
      dsimp [n]
      ring
    have hg_deriv : HasDerivAt g 1 s := (hasDerivAt_id s).sub_const a
    have hW_deriv : HasDerivAt W (β * Real.cos (g s)) s := by
      have hsin := hg_deriv.sin
      have hmul := hsin.const_mul β
      have hadd := hmul.const_add 1
      convert hadd using 1
      ring
    have hWc_deriv : HasDerivAt (fun t => (W t : ℂ)) ((β * Real.cos (g s) : ℝ) : ℂ) s :=
      hW_deriv.ofReal_comp
    have hP_deriv : HasDerivAt P (ε s + Complex.I * n s) s := by
      have hmul := hWc_deriv.mul hn_deriv
      convert hmul using 1
      dsimp [ε, W]
      rw [mul_comm Complex.I (g s : ℂ), Complex.exp_mul_I]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hP_div_norm s hs_Icc]
    dsimp [r]
    refine ⟨?_, ?_⟩
    · simpa using hX_deriv
    · simpa using hP_deriv
  refine ⟨X, P, ε, r, a, ?_, hXl, hPl, hX_circle, ⟨n a, hn_norm a, hPa, hXa_id⟩⟩
  refine {
    le := hal
    position_continuous := hX_cont.continuousOn
    momentum_continuous := hP_cont.continuousOn
    momentum_ne := fun s hs h0 => by
      have := hP_norm s hs
      rw [h0, norm_zero] at this
      linarith [hW_pos s hs]
    field_measurable := hε_cont.measurable
    field_le := fun s => by
      dsimp [ε]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
        norm_exp_I_mul_real, hn_norm, mul_one, mul_one]
    speed_measurable := measurable_const
    speed_bounds := ⟨1, 1, zero_lt_one, fun _ => ⟨le_refl 1, le_refl 1⟩⟩
    equations := ⟨∅, countable_empty, fun s hs => hderiv s hs.1⟩
  }

end HillasLimit
