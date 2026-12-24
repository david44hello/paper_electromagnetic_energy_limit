-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.Flight
public import HillasLimit.Proofs.Ode

/-!
# Theorem 2.4, steps 7 and 9: time as the parameter, rest mass, and a smooth electric field

Units with `q = c = B = R = 1`, rest mass `μ ≥ 0`.
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology ContDiff

/-- The velocity `P / √(|P|² + μ²)` of a particle with the rest mass `μ` in units with `c = 1`. -/
noncomputable def unitVelocity (μ : ℝ) (P : ℂ) : ℂ := P / √(‖P‖ ^ 2 + μ ^ 2)

/-- A motion in the plane from the time `0` to the time `T`, under the electric field `ε(t)`. -/
structure IsPlaneMotion (μ β : ℝ) (X P ε : ℝ → ℂ) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  position_ac : AbsolutelyContinuousOnInterval X 0 T
  momentum_ac : AbsolutelyContinuousOnInterval P 0 T
  momentum_ne : ∀ t ∈ Icc 0 T, P t ≠ 0
  field_measurable : Measurable ε
  field_le : ∀ t, ‖ε t‖ ≤ β
  position_deriv : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt X (unitVelocity μ (P t)) t
  momentum_deriv : ∀ᵐ t, t ∈ Icc 0 T →
    HasDerivAt P (ε t + Complex.I * unitVelocity μ (P t)) t

/-- A continuous function whose derivative is bounded off a countable set has a Lipschitz constant. -/
private lemma lipschitzOnWith_of_off_countable {f : ℝ → ℂ} {a b : ℝ} {L : NNReal} {C : Set ℝ}
    (hf : ContinuousOn f (Icc a b)) (hC : C.Countable)
    (hd : ∀ s ∈ Ioo a b \ C, DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ L) :
    LipschitzOnWith L f (Icc a b) := by
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (f s) (f t) ≤ L * dist s t := by
    intro s hs t ht hst
    have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
    have hbd : ∀ᵐ u, u ∈ uIoc s t → ‖deriv f u‖ ≤ L := by
      filter_upwards [hC.ae_notMem volume, (countable_singleton t).ae_notMem volume] with u h1 h2 hu
      rw [uIoc_of_le hst] at hu
      exact (hd u ⟨hsub ⟨hu.1, lt_of_le_of_ne hu.2 h2⟩, h1⟩).2
    have hint : IntervalIntegrable (deriv f) volume s t := by
      refine (intervalIntegrable_const (c := (L : ℝ))).mono_fun'
        (measurable_deriv f).aestronglyMeasurable ?_
      exact (ae_restrict_iff' measurableSet_uIoc).2 hbd
    have h1 := integral_eq_of_hasDerivAt_off_countable f (deriv f) hC
      (hf.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2))
      (fun u hu => (hd u ⟨hsub (by simpa [hst] using hu.1), hu.2⟩).1.hasDerivAt) hint
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const_ae hbd
    rw [h1] at h2
    rwa [dist_comm (f s), dist_comm s, dist_eq_norm, Real.dist_eq]
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rcases le_total s t with hst | hst
  · exact key s hs t ht hst
  · rw [dist_comm (f s), dist_comm s]
    exact key t ht s hs hst

/-- A new parameter `t` with `dt/ds = ρ(s)`, where `ρ` is only measurable and lies between two positive
numbers. -/
private lemma exists_time_change {ρ : ℝ → ℝ} {k L a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    (hρ : Measurable ρ) (hkρ : ∀ s, k ≤ ρ s) (hρL : ∀ s, ρ s ≤ L) :
    ∃ (T : ℝ) (σ : ℝ → ℝ), 0 ≤ T ∧ σ 0 = a ∧ σ T = b ∧ (∃ K, LipschitzWith K σ) ∧
      MapsTo σ (Icc 0 T) (Icc a b) ∧ (∀ N : Set ℝ, volume N = 0 → ∀ᵐ t, σ t ∉ N) ∧
      ∀ᵐ t, HasDerivAt σ (ρ (σ t))⁻¹ t := by
  have hρpos : ∀ s, 0 < ρ s := fun s => hk.trans_le (hkρ s)
  have hL : 0 < L := (hρpos a).trans_le (hρL a)
  have hint : ∀ s t, IntervalIntegrable ρ volume s t := fun s t =>
    (intervalIntegrable_const (c := L)).mono_fun' hρ.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        change ‖ρ u‖ ≤ L
        rw [Real.norm_of_nonneg (hρpos u).le]
        exact hρL u)
  let τ : ℝ → ℝ := fun s => ∫ u in a..s, ρ u
  have hτa : τ a = 0 := intervalIntegral.integral_same
  have hdiff : ∀ s t, τ t - τ s = ∫ u in s..t, ρ u := fun s t =>
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  have hlow : ∀ s t, s ≤ t → k * (t - s) ≤ τ t - τ s := fun s t hst => by
    rw [hdiff]
    have h1 := intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := k)) (hint s t)
      fun u _ => hkρ u
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hupp : ∀ s t, s ≤ t → τ t - τ s ≤ L * (t - s) := fun s t hst => by
    rw [hdiff]
    have h1 := intervalIntegral.integral_mono_on hst (hint s t) (intervalIntegrable_const (c := L))
      fun u _ => hρL u
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hmono : StrictMono τ := fun s t hst => by
    have h1 := hlow s t hst.le
    have h2 := mul_pos hk (sub_pos.2 hst)
    linarith
  have hτL : LipschitzWith (Real.toNNReal L) τ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ hL.le, Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 (hmono.monotone hst)),
        abs_of_nonneg (sub_nonneg.2 hst)]
      exact hupp s t hst
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono.monotone hst)), abs_of_nonneg (sub_nonneg.2 hst)]
      exact hupp t s hst
  have hsurj : Function.Surjective τ := fun y => by
    have hy : k * (|y| / k) = |y| := mul_div_cancel₀ _ hk.ne'
    have hy0 : 0 ≤ |y| / k := by positivity
    refine mem_range_of_exists_le_of_exists_ge hτL.continuous ⟨a - |y| / k, ?_⟩ ⟨a + |y| / k, ?_⟩
    · have h1 := hlow (a - |y| / k) a (by linarith)
      rw [sub_sub_cancel, hy, hτa] at h1
      linarith [neg_abs_le y]
    · have h1 := hlow a (a + |y| / k) (by linarith)
      rw [add_sub_cancel_left, hy, hτa] at h1
      linarith [le_abs_self y]
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective τ hsurj
  let σ : ℝ → ℝ := e.symm
  have hτσ : ∀ t, τ (σ t) = t := fun t => e.apply_symm_apply t
  have hστ : ∀ s, σ (τ s) = s := fun s => e.symm_apply_apply s
  have hσmono : Monotone σ := e.symm.monotone
  have hσ0 : σ 0 = a := by rw [← hτa, hστ]
  have hnull : ∀ N : Set ℝ, volume N = 0 → ∀ᵐ t, σ t ∉ N := fun N hN => by
    have h1 : volume (τ '' N) = 0 := by
      have h2 := hτL.hausdorffMeasure_image_le zero_le_one N
      rw [hausdorffMeasure_real, hN, mul_zero] at h2
      exact nonpos_iff_eq_zero.1 h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with t ht htN
    exact ht ⟨σ t, htN, hτσ t⟩
  refine ⟨τ b, σ, ?_, hσ0, hστ b, ⟨Real.toNNReal k⁻¹, ?_⟩, ?_, hnull, ?_⟩
  · rw [← hτa]
    exact hmono.monotone hab
  · have key : ∀ s t, s ≤ t → σ t - σ s ≤ k⁻¹ * (t - s) := fun s t hst => by
      have h1 := hlow _ _ (hσmono hst)
      rw [hτσ, hτσ] at h1
      rwa [← div_eq_inv_mul, le_div_iff₀' hk]
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ (inv_pos.2 hk).le, Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 (hσmono hst)),
        abs_of_nonneg (sub_nonneg.2 hst)]
      exact key s t hst
    · rw [abs_of_nonneg (sub_nonneg.2 (hσmono hst)), abs_of_nonneg (sub_nonneg.2 hst)]
      exact key t s hst
  · intro t ht
    rw [← hσ0, ← hστ b]
    exact ⟨hσmono ht.1, hσmono ht.2⟩
  · have hloc : LocallyIntegrable ρ volume := fun s =>
      ⟨Ioc (s - 1) (s + 1), Ioc_mem_nhds (by linarith) (by linarith),
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 (hint _ _)⟩
    have h1 : volume {s | ¬ ∀ c, HasDerivAt (fun x => ∫ u in c..x, ρ u) (ρ s) s} = 0 :=
      ae_iff.1 (LocallyIntegrable.ae_hasDerivAt_integral hloc)
    filter_upwards [hnull _ h1] with t ht
    have h2 : HasDerivAt τ (ρ (σ t)) (σ t) := not_not.1 ht a
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt h2 (hρpos _).ne'
      (Eventually.of_forall hτσ)

/-- Steps 7 and 9: the same path with the time as the parameter, for a rest mass `μ`. The electric field
is `|v|` times the one of the flight. -/
theorem IsFlight.exists_planeMotion {β μ a b : ℝ} {X P ε : ℝ → ℂ} {r : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hβ : 0 < β) (h : IsFlight β X P ε r a b) :
    ∃ (X' P' ε' : ℝ → ℂ) (T : ℝ), IsPlaneMotion μ β X' P' ε' T ∧ P' 0 = P a ∧ P' T = P b ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ Icc a b, X' t = X s := by
  obtain ⟨k, M, hk, hr⟩ := h.speed_bounds
  obtain ⟨C, hC, heq⟩ := h.equations
  have hab := h.le
  -- the speed of the particle
  let clamp : ℝ → ℝ := fun s => max a (min s b)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s, clamp s ∈ Icc a b := fun s =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc a b, clamp s = s := fun s hs => by
    simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let V : ℝ → ℝ := fun s => ‖P (clamp s)‖ / √(‖P (clamp s)‖ ^ 2 + μ ^ 2)
  have hPpos : ∀ s, 0 < ‖P (clamp s)‖ := fun s => norm_pos_iff.2 (h.momentum_ne _ (hclamp_mem s))
  have hroot : ∀ s, 0 < √(‖P (clamp s)‖ ^ 2 + μ ^ 2) := fun s =>
    Real.sqrt_pos.2 (by have := hPpos s; positivity)
  have hVpos : ∀ s, 0 < V s := fun s => div_pos (hPpos s) (hroot s)
  have hVone : ∀ s, V s ≤ 1 := fun s => by
    refine (div_le_one (hroot s)).2 (Real.le_sqrt_of_sq_le ?_)
    linarith [sq_nonneg μ]
  have hPcont : Continuous fun s => ‖P (clamp s)‖ :=
    (h.momentum_continuous.comp_continuous hclamp_cont hclamp_mem).norm
  have hVcont : Continuous V :=
    hPcont.div ((hPcont.pow 2).add continuous_const).sqrt fun s => (hroot s).ne'
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hVcont.continuousOn
  have hVmin : ∀ s, V s₀ ≤ V s := fun s => by
    have h1 : V s₀ ≤ V (clamp s) := hs₀ (hclamp_mem s)
    simpa only [V, hclamp_eq _ (hclamp_mem s)] using h1
  -- the time as a function of the parameter, and its inverse
  have hM : 0 < M := hk.trans_le ((hr a).1.trans (hr a).2)
  have hrpos : ∀ s, 0 < r s := fun s => hk.trans_le (hr s).1
  obtain ⟨T, σ, hT, hσ0, hσT, ⟨K, hσL⟩, hσmaps, hσnull, hσd⟩ :=
    exists_time_change (ρ := fun s => r s / V s) (L := M / V s₀) hk hab
      (h.speed_measurable.div hVcont.measurable)
      (fun s => (hr s).1.trans ((le_div_iff₀ (hVpos s)).2
        (mul_le_of_le_one_right (hrpos s).le (hVone s))))
      (fun s => div_le_div₀ hM.le (hr s).2 (hVpos s₀) (hVmin s))
  have hdir : ∀ s ∈ Icc a b, ‖P s / (‖P s‖ : ℂ)‖ = 1 := fun s hs => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h.momentum_ne s hs))]
  -- position and momentum have a Lipschitz constant
  have hXL : LipschitzOnWith (Real.toNNReal M) X (Icc a b) := by
    refine lipschitzOnWith_of_off_countable h.position_continuous hC fun s hs => ?_
    have h1 := (heq s hs).1
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.deriv, norm_mul, hdir s (Ioo_subset_Icc_self hs.1), Complex.norm_real,
      Real.norm_of_nonneg (hrpos s).le, mul_one, Real.coe_toNNReal _ hM.le]
    exact (hr s).2
  have hPL : LipschitzOnWith (Real.toNNReal (M * (β + 1))) P (Icc a b) := by
    refine lipschitzOnWith_of_off_countable h.momentum_continuous hC fun s hs => ?_
    have h1 := (heq s hs).2
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrpos s).le,
      Real.coe_toNNReal _ (by positivity)]
    refine mul_le_mul (hr s).2 ((norm_add_le _ _).trans ?_) (norm_nonneg _) hM.le
    rw [norm_mul, Complex.norm_I, one_mul, hdir s (Ioo_subset_Icc_self hs.1)]
    linarith [h.field_le s]
  have hσmaps' : MapsTo σ (uIcc 0 T) (Icc a b) := by rwa [uIcc_of_le hT]
  -- at almost every time the parameter is a point where the equations hold
  have hgood : ∀ᵐ t, t ∈ Icc 0 T → σ t ∈ Ioo a b \ C := by
    filter_upwards [hσnull C (hC.measure_zero _), hσnull {a} (measure_singleton _),
      hσnull {b} (measure_singleton _)] with t h1 h2 h3 ht
    have h4 := hσmaps ht
    exact ⟨⟨lt_of_le_of_ne h4.1 (Ne.symm h2), lt_of_le_of_ne h4.2 h3⟩, h1⟩
  have hvel : ∀ s ∈ Icc a b, ((r s / V s)⁻¹ : ℝ) • ((r s : ℂ) * (P s / ‖P s‖)) =
      unitVelocity μ (P s) := fun s hs => by
    have h1 : ((r s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrpos s).ne'
    have h2 : ((‖P s‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h.momentum_ne s hs))
    have h3 : V s = ‖P s‖ / √(‖P s‖ ^ 2 + μ ^ 2) := by simp only [V, hclamp_eq s hs]
    have h4 : ((√(‖P s‖ ^ 2 + μ ^ 2) : ℝ) : ℂ) ≠ 0 := by
      have := hroot s
      rw [hclamp_eq s hs] at this
      exact Complex.ofReal_ne_zero.2 this.ne'
    rw [Complex.real_smul, h3, unitVelocity, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_div]
    field_simp
  have hfield : ∀ s ∈ Icc a b, ((r s / V s)⁻¹ : ℝ) •
      ((r s : ℂ) * (ε s + Complex.I * (P s / ‖P s‖))) =
      (V s : ℂ) * ε s + Complex.I * unitVelocity μ (P s) := fun s hs => by
    have h1 : ((r s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hrpos s).ne'
    have h2 : (((r s / V s)⁻¹ : ℝ) : ℂ) * (r s : ℂ) = (V s : ℂ) := by
      rw [inv_div, Complex.ofReal_div, div_mul_cancel₀ _ h1]
    rw [← hvel s hs, Complex.real_smul, Complex.real_smul, ← h2]
    ring
  refine ⟨X ∘ σ, P ∘ σ, fun t => (V (σ t) : ℂ) * ε (σ t), T, ?_, by simp [hσ0], by simp [hσT],
    fun t ht => ⟨σ t, hσmaps ht, rfl⟩⟩
  refine
    { nonneg := hT
      position_ac := (hXL.comp hσL.lipschitzOnWith hσmaps').absolutelyContinuousOnInterval
      momentum_ac := (hPL.comp hσL.lipschitzOnWith hσmaps').absolutelyContinuousOnInterval
      momentum_ne := fun t ht => h.momentum_ne _ (hσmaps ht)
      field_measurable := (Complex.measurable_ofReal.comp
        (hVcont.measurable.comp hσL.continuous.measurable)).mul
          (h.field_measurable.comp hσL.continuous.measurable)
      field_le := fun t => ?_
      position_deriv := ?_
      momentum_deriv := ?_ }
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hVpos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hVone _)).trans (h.field_le _)
  · filter_upwards [hgood, hσd] with t h1 h2 ht
    have h3 := (heq _ (h1 ht)).1.scomp t h2
    rwa [hvel _ (hσmaps ht)] at h3
  · filter_upwards [hgood, hσd] with t h1 h2 ht
    have h3 := (heq _ (h1 ht)).2.scomp t h2
    rwa [hfield _ (hσmaps ht)] at h3

end HillasLimit
