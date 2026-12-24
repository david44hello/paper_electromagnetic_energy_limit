-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.CertBound
public import HillasLimit.Proofs.CertPoly

/-!
# One check for a whole interval of `β`

A pair `(A, D)` of positive numbers stands for `β = D / A`. A cell holds the two ends `(A₁, D₁)`,
`(A₂, D₂)` of a segment of such pairs, and one test polynomial for each end. For a point in between,
the test function is the mean of the two with the same weights. All conditions are then polynomials
in the weight `t` and in `v = 1 - cos (ψ/2)`. They are written with the products `(1-t)^i t^j`, and
it is enough that the coefficients, polynomials in `v`, are not negative.
-/

@[expose] public section

namespace HillasLimit.Cert

open Set

/-- The data of one cell. The test functions are `v k₁(v) / N` and `v k₂(v) / N` for
`0 ≤ v ≤ stop / m`. -/
structure Cell where
  /-- common denominator of the coefficients -/
  N : ℤ
  /-- denominator of the points on the `v` axis -/
  m : ℤ
  /-- last point, times `m` -/
  stop : ℤ
  /-- first end of the segment -/
  A₁ : ℤ
  /-- first end of the segment -/
  D₁ : ℤ
  /-- second end of the segment -/
  A₂ : ℤ
  /-- second end of the segment -/
  D₂ : ℤ
  /-- test polynomial for the first end -/
  k₁ : List ℤ
  /-- test polynomial for the second end -/
  k₂ : List ℤ

namespace Cell

variable (c : Cell)

/-- `4 N (1 - v)` -/
def T : List ℤ := [4 * c.N, -4 * c.N]
/-- Coefficient of `(1-t)²` in `4 N (1 - v) - A g'`. -/
def X₀ : List ℤ := sub c.T (smul c.A₁ (scaleIndex 1 c.k₁))
/-- Coefficient of `(1-t) t` in `4 N (1 - v) - A g'`. -/
def X₁ : List ℤ :=
  sub (smul 2 c.T) (add (smul c.A₁ (scaleIndex 1 c.k₂)) (smul c.A₂ (scaleIndex 1 c.k₁)))
/-- Coefficient of `t²` in `4 N (1 - v) - A g'`. -/
def X₂ : List ℤ := sub c.T (smul c.A₂ (scaleIndex 1 c.k₂))
/-- Coefficient of `(1-t)²` in `D g'`. -/
def Y₀ : List ℤ := smul c.D₁ (scaleIndex 1 c.k₁)
/-- Coefficient of `(1-t) t` in `D g'`. -/
def Y₁ : List ℤ := add (smul c.D₁ (scaleIndex 1 c.k₂)) (smul c.D₂ (scaleIndex 1 c.k₁))
/-- Coefficient of `t²` in `D g'`. -/
def Y₂ : List ℤ := smul c.D₂ (scaleIndex 1 c.k₂)
/-- Coefficient of `(1-t)²` in `D g / v`. -/
def Z₀ : List ℤ := smul c.D₁ c.k₁
/-- Coefficient of `(1-t) t` in `D g / v`. -/
def Z₁ : List ℤ := add (smul c.D₁ c.k₂) (smul c.D₂ c.k₁)
/-- Coefficient of `t²` in `D g / v`. -/
def Z₂ : List ℤ := smul c.D₂ c.k₂

/-- `(2 - v) (x - y) - 4 v z` -/
def combine (x y z : List ℤ) : List ℤ := sub (mul [2, -1] (sub x y)) (0 :: smul 4 z)

/-- Coefficient of `(1-t)⁴` in the main inequality. -/
def P₀ : List ℤ := combine (mul c.X₀ c.X₀) (mul c.Y₀ c.Y₀) (mul c.Z₀ c.Z₀)
/-- Coefficient of `(1-t)³ t` in the main inequality. -/
def P₁ : List ℤ :=
  combine (smul 2 (mul c.X₀ c.X₁)) (smul 2 (mul c.Y₀ c.Y₁)) (smul 2 (mul c.Z₀ c.Z₁))
/-- Coefficient of `(1-t)² t²` in the main inequality. -/
def P₂ : List ℤ :=
  combine (add (mul c.X₁ c.X₁) (smul 2 (mul c.X₀ c.X₂)))
    (add (mul c.Y₁ c.Y₁) (smul 2 (mul c.Y₀ c.Y₂))) (add (mul c.Z₁ c.Z₁) (smul 2 (mul c.Z₀ c.Z₂)))
/-- Coefficient of `(1-t) t³` in the main inequality. -/
def P₃ : List ℤ :=
  combine (smul 2 (mul c.X₁ c.X₂)) (smul 2 (mul c.Y₁ c.Y₂)) (smul 2 (mul c.Z₁ c.Z₂))
/-- Coefficient of `t⁴` in the main inequality. -/
def P₄ : List ℤ := combine (mul c.X₂ c.X₂) (mul c.Y₂ c.Y₂) (mul c.Z₂ c.Z₂)

/-- Coefficient of `(1-t)²` in the inequality for the bound `K(β) ≤ num/den (1 + 2 β)`. -/
def F₀ (num den : ℤ) : List ℤ :=
  sub (smul (num * (c.A₁ + 2 * c.D₁)) (0 :: c.k₁)) [2 * den * c.N]
/-- Coefficient of `(1-t) t` in the inequality for the bound `K(β) ≤ num/den (1 + 2 β)`. -/
def F₁ (num den : ℤ) : List ℤ :=
  sub (add (smul (num * (c.A₁ + 2 * c.D₁)) (0 :: c.k₂))
    (smul (num * (c.A₂ + 2 * c.D₂)) (0 :: c.k₁))) [4 * den * c.N]
/-- Coefficient of `t²` in the inequality for the bound `K(β) ≤ num/den (1 + 2 β)`. -/
def F₂ (num den : ℤ) : List ℤ :=
  sub (smul (num * (c.A₂ + 2 * c.D₂)) (0 :: c.k₂)) [2 * den * c.N]

/-- The conditions of one cell for the bound `K(β) ≤ num/den (1 + 2 β)`. -/
structure Valid (num den : ℤ) : Prop where
  N_pos : 0 < c.N
  m_pos : 0 < c.m
  num_pos : 0 < num
  den_pos : 0 < den
  stop_nonneg : 0 ≤ c.stop
  stop_lt : c.stop < c.m
  X₀ : ∃ bs, nonnegOn c.m c.X₀ 0 bs c.stop = true
  X₁ : ∃ bs, nonnegOn c.m c.X₁ 0 bs c.stop = true
  X₂ : ∃ bs, nonnegOn c.m c.X₂ 0 bs c.stop = true
  P₀ : ∃ bs, nonnegOn c.m c.P₀ 0 bs c.stop = true
  P₁ : ∃ bs, nonnegOn c.m c.P₁ 0 bs c.stop = true
  P₂ : ∃ bs, nonnegOn c.m c.P₂ 0 bs c.stop = true
  P₃ : ∃ bs, nonnegOn c.m c.P₃ 0 bs c.stop = true
  P₄ : ∃ bs, nonnegOn c.m c.P₄ 0 bs c.stop = true
  F₀ : nonnegOn c.m (c.F₀ num den) c.stop [] c.stop = true
  F₁ : nonnegOn c.m (c.F₁ num den) c.stop [] c.stop = true
  F₂ : nonnegOn c.m (c.F₂ num den) c.stop [] c.stop = true

theorem eval_combine (x y z : List ℤ) (v : ℝ) :
    eval (combine x y z) v = (2 - v) * (eval x v - eval y v) - 4 * v * eval z v := by
  simp only [combine, eval_sub, eval_mul, eval_smul, eval]; push_cast; ring

variable {c}

/-- The first inequality for the mean of the two test functions. -/
theorem Valid.first {num den : ℤ} (h : c.Valid num den) {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ (c.stop : ℝ) / c.m) :
    0 ≤ 4 * c.N * (1 - v) - ((1 - t) * c.A₁ + t * c.A₂)
      * ((1 - t) * eval (scaleIndex 1 c.k₁) v + t * eval (scaleIndex 1 c.k₂) v) := by
  have h0 : ((0 : ℤ) : ℝ) / c.m ≤ v := by simpa using hv
  have ht1 : 0 ≤ 1 - t := by linarith
  obtain ⟨b0, h1⟩ := h.X₀
  obtain ⟨b1, h2⟩ := h.X₁
  obtain ⟨b2, h3⟩ := h.X₂
  have e0 := eval_nonneg h.m_pos b0 h1 h0 hv'
  have e1 := eval_nonneg h.m_pos b1 h2 h0 hv'
  have e2 := eval_nonneg h.m_pos b2 h3 h0 hv'
  have key : 0 ≤ (1 - t) ^ 2 * eval c.X₀ v + (1 - t) * t * eval c.X₁ v + t ^ 2 * eval c.X₂ v := by
    positivity
  refine key.trans_eq ?_
  simp only [Cell.X₀, Cell.X₁, Cell.X₂, T, eval_sub, eval_add, eval_smul, eval]
  push_cast; ring

/-- The main inequality for the mean of the two test functions. -/
theorem Valid.second {num den : ℤ} (h : c.Valid num den) {t v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ (c.stop : ℝ) / c.m) :
    0 ≤ (2 - v) * ((4 * c.N * (1 - v) - ((1 - t) * c.A₁ + t * c.A₂)
        * ((1 - t) * eval (scaleIndex 1 c.k₁) v + t * eval (scaleIndex 1 c.k₂) v)) ^ 2
      - (((1 - t) * c.D₁ + t * c.D₂)
        * ((1 - t) * eval (scaleIndex 1 c.k₁) v + t * eval (scaleIndex 1 c.k₂) v)) ^ 2)
      - 4 * v * (((1 - t) * c.D₁ + t * c.D₂) * ((1 - t) * eval c.k₁ v + t * eval c.k₂ v)) ^ 2 := by
  have h0 : ((0 : ℤ) : ℝ) / c.m ≤ v := by simpa using hv
  have ht1 : 0 ≤ 1 - t := by linarith
  obtain ⟨b0, h1⟩ := h.P₀
  obtain ⟨b1, h2⟩ := h.P₁
  obtain ⟨b2, h3⟩ := h.P₂
  obtain ⟨b3, h4⟩ := h.P₃
  obtain ⟨b4, h5⟩ := h.P₄
  have e0 := eval_nonneg h.m_pos b0 h1 h0 hv'
  have e1 := eval_nonneg h.m_pos b1 h2 h0 hv'
  have e2 := eval_nonneg h.m_pos b2 h3 h0 hv'
  have e3 := eval_nonneg h.m_pos b3 h4 h0 hv'
  have e4 := eval_nonneg h.m_pos b4 h5 h0 hv'
  have key : 0 ≤ (1 - t) ^ 4 * eval c.P₀ v + (1 - t) ^ 3 * t * eval c.P₁ v
      + (1 - t) ^ 2 * t ^ 2 * eval c.P₂ v + (1 - t) * t ^ 3 * eval c.P₃ v
      + t ^ 4 * eval c.P₄ v := by
    positivity
  refine key.trans_eq ?_
  simp only [Cell.P₀, Cell.P₁, Cell.P₂, Cell.P₃, Cell.P₄, Cell.X₀, Cell.X₁, Cell.X₂, Cell.Y₀,
    Cell.Y₁, Cell.Y₂, Cell.Z₀, Cell.Z₁, Cell.Z₂, T, eval_combine, eval_sub, eval_add, eval_smul,
    eval_mul, eval]
  push_cast; ring

/-- The inequality at the last point. -/
theorem Valid.third {num den : ℤ} (h : c.Valid num den) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2 * den * c.N ≤ num * (((1 - t) * c.A₁ + t * c.A₂) + 2 * ((1 - t) * c.D₁ + t * c.D₂))
      * ((c.stop : ℝ) / c.m * ((1 - t) * eval c.k₁ ((c.stop : ℝ) / c.m)
        + t * eval c.k₂ ((c.stop : ℝ) / c.m))) := by
  have ht1 : 0 ≤ 1 - t := by linarith
  have e0 := eval_nonneg h.m_pos [] h.F₀ le_rfl le_rfl
  have e1 := eval_nonneg h.m_pos [] h.F₁ le_rfl le_rfl
  have e2 := eval_nonneg h.m_pos [] h.F₂ le_rfl le_rfl
  have key := add_nonneg (add_nonneg (mul_nonneg (sq_nonneg (1 - t)) e0)
    (mul_nonneg (mul_nonneg ht1 ht) e1)) (mul_nonneg (sq_nonneg t) e2)
  rw [← sub_nonneg]
  refine key.trans_eq ?_
  simp only [Cell.F₀, Cell.F₁, Cell.F₂, eval_sub, eval_add, eval_smul, eval]
  push_cast; ring

/-- A cell gives the bound for each `β` between its ends. -/
theorem Valid.bound {num den : ℤ} (h : c.Valid num den) {β s t : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hA : (1 - t) * c.A₁ + t * c.A₂ = s)
    (hD : (1 - t) * c.D₁ + t * c.D₂ = s * β) : limitConstant β ≤ num / den * (1 + 2 * β) := by
  have hN : (0 : ℝ) < c.N := by exact_mod_cast h.N_pos
  have hm : (0 : ℝ) < c.m := by exact_mod_cast h.m_pos
  have hnum : (0 : ℝ) < num := by exact_mod_cast h.num_pos
  have hden : (0 : ℝ) < den := by exact_mod_cast h.den_pos
  have he0 : 0 ≤ (c.stop : ℝ) / c.m := div_nonneg (by exact_mod_cast h.stop_nonneg) hm.le
  have he1 : (c.stop : ℝ) / c.m < 1 := by rw [div_lt_one hm]; exact_mod_cast h.stop_lt
  have h1 := fun v (hv : v ∈ Icc (0 : ℝ) ((c.stop : ℝ) / c.m)) => h.first ht ht' hv.1 hv.2
  have h2 := fun v (hv : v ∈ Icc (0 : ℝ) ((c.stop : ℝ) / c.m)) => h.second ht ht' hv.1 hv.2
  have h3 := h.third ht ht'
  rw [hA] at h1 h2 h3
  rw [hD] at h2 h3
  set e : ℝ := (c.stop : ℝ) / c.m
  set g : ℝ → ℝ := fun v => ((1 - t) * (v * eval c.k₁ v) + t * (v * eval c.k₂ v)) / c.N with hg
  set g' : ℝ → ℝ := fun v =>
    ((1 - t) * eval (scaleIndex 1 c.k₁) v + t * eval (scaleIndex 1 c.k₂) v) / c.N with hg'
  have hder : ∀ v, HasDerivAt g (g' v) v := fun v =>
    (((hasDerivAt_mul_eval c.k₁ v).const_mul (1 - t)).add
      ((hasDerivAt_mul_eval c.k₂ v).const_mul t)).div_const _
  have h4 : 2 * den ≤ num * (s * (1 + 2 * β)) * g e := by
    have : num * (s * (1 + 2 * β)) * g e = num * (s + 2 * (s * β))
        * (e * ((1 - t) * eval c.k₁ e + t * eval c.k₂ e)) / c.N := by simp only [hg]; ring
    rw [this, le_div_iff₀ hN]; exact h3
  have h5 : 0 < g e := by
    have : 0 < num * (s * (1 + 2 * β)) := by positivity
    exact (mul_pos_iff_of_pos_left this).1 (lt_of_lt_of_le (by positivity) h4)
  have h6 := limitConstant_le_of_subsolution (A := s) (D := s * β) (e := e) (g := g) (g' := g')
    hs (by positivity) he0 he1 hder (by simp [hg]) ?_ ?_ h5
  · rw [mul_div_cancel_left₀ _ hs.ne'] at h6
    refine h6.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden]
    linarith
  · intro v hv
    have h7 := div_nonneg (h1 v hv) hN.le
    refine h7.trans_eq ?_
    simp only [hg']; field_simp
  · intro v hv
    have h7 := div_nonneg (mul_nonneg hv.1 (h2 v hv)) (sq_nonneg (c.N : ℝ))
    rw [← sub_nonneg]
    refine h7.trans_eq ?_
    simp only [hg, hg']; field_simp; ring

/-- The bound for a cell with `A₁ + D₁ = A₂ + D₂ = 20`. -/
theorem Valid.bound_twenty {num den : ℤ} (h : c.Valid num den) (h₁ : c.A₁ + c.D₁ = 20)
    (h₂ : c.A₂ + c.D₂ = 20) (h₃ : c.D₁ < c.D₂) {β : ℝ} (hβ : 0 < β)
    (h₄ : c.D₁ * (1 + β) ≤ 20 * β) (h₅ : 20 * β ≤ c.D₂ * (1 + β)) :
    limitConstant β ≤ num / den * (1 + 2 * β) := by
  have h₁' : (c.A₁ : ℝ) = 20 - c.D₁ := by
    have : (c.A₁ : ℝ) + c.D₁ = 20 := by exact_mod_cast h₁
    linarith
  have h₂' : (c.A₂ : ℝ) = 20 - c.D₂ := by
    have : (c.A₂ : ℝ) + c.D₂ = 20 := by exact_mod_cast h₂
    linarith
  have hd : (0 : ℝ) < c.D₂ - c.D₁ := by
    have : (c.D₁ : ℝ) < c.D₂ := by exact_mod_cast h₃
    linarith
  have hβ1 : 0 < 1 + β := by linarith
  have hx1 : (c.D₁ : ℝ) ≤ 20 * β / (1 + β) := by rwa [le_div_iff₀ hβ1]
  have hx2 : 20 * β / (1 + β) ≤ c.D₂ := by rwa [div_le_iff₀ hβ1]
  have hx3 : 20 / (1 + β) = 20 - 20 * β / (1 + β) := by field_simp; ring
  refine h.bound (s := 20 / (1 + β)) (t := (20 * β / (1 + β) - c.D₁) / (c.D₂ - c.D₁)) hβ
    (by positivity) (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith)) ?_ ?_
  · rw [h₁', h₂', hx3]; field_simp; ring
  · rw [div_mul_eq_mul_div]; field_simp; ring

/-- The same bound, with the integers of the cell written as real numbers. -/
theorem Valid.bound_real {num den : ℤ} (h : c.Valid num den) {r d₁ d₂ β : ℝ}
    (h₁ : c.A₁ + c.D₁ = 20) (h₂ : c.A₂ + c.D₂ = 20) (h₃ : c.D₁ < c.D₂) (hr : (num : ℝ) / den = r)
    (hd₁ : (c.D₁ : ℝ) = d₁) (hd₂ : (c.D₂ : ℝ) = d₂) (hβ : 0 < β) (h₄ : d₁ * (1 + β) ≤ 20 * β)
    (h₅ : 20 * β ≤ d₂ * (1 + β)) : limitConstant β ≤ r * (1 + 2 * β) := by
  subst hr hd₁ hd₂
  exact h.bound_twenty h₁ h₂ h₃ hβ h₄ h₅

end Cell

end HillasLimit.Cert
