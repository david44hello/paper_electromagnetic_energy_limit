-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Polynomials with integer coefficients that are not negative on an interval

A polynomial is the list of its coefficients, the constant one first. The check
`nonnegOn m p a bs b` cuts the interval from `a/m` to `b/m` at the points `c/m`, `c` in `bs`. On
each piece it writes the polynomial in a variable `x` that runs from `0` to `1`, and finds a lower
bound from the signs of the coefficients. Everything is done with integers.
-/

@[expose] public section

namespace HillasLimit.Cert

/-- The value of a polynomial at a real point. -/
def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * eval p x

/-- Sum of two polynomials. -/
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, d :: q => (c + d) :: add p q

/-- Product of a number and a polynomial. -/
def smul (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => (a * c) :: smul a p

/-- Product of two polynomials. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => add (smul c q) (0 :: mul p q)

/-- Difference of two polynomials. -/
def sub (p q : List ℤ) : List ℤ := add p (smul (-1) q)

theorem eval_add (p q : List ℤ) (x : ℝ) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons c p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons d q => simp only [add, eval, ih, Int.cast_add]; ring

theorem eval_smul (a : ℤ) (p : List ℤ) (x : ℝ) : eval (smul a p) x = a * eval p x := by
  induction p with
  | nil => simp [smul, eval]
  | cons c p ih => simp only [smul, eval, ih, Int.cast_mul]; ring

theorem eval_mul (p q : List ℤ) (x : ℝ) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons c p ih => simp only [mul, eval, eval_add, eval_smul, ih, Int.cast_zero]; ring

theorem eval_sub (p q : List ℤ) (x : ℝ) : eval (sub p q) x = eval p x - eval q x := by
  simp only [sub, eval_add, eval_smul]; push_cast; ring

/-- The coefficients of the derivative of `v p(v)`: the `i`-th one is multiplied by `i + n`. -/
def scaleIndex : ℤ → List ℤ → List ℤ
  | _, [] => []
  | n, c :: p => (n * c) :: scaleIndex (n + 1) p

theorem hasDerivAt_eval_aux (p : List ℤ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun v => v ^ (n + 1) * eval p v) (x ^ n * eval (scaleIndex (n + 1) p) x) x := by
  induction p generalizing n with
  | nil => simpa [eval, scaleIndex] using hasDerivAt_const x (0 : ℝ)
  | cons c p ih =>
    have h1 : HasDerivAt (fun v : ℝ => v ^ (n + 1) * (c : ℝ))
        (((n + 1 : ℕ) : ℝ) * x ^ n * c) x := by
      simpa using (hasDerivAt_pow (n + 1) x).mul_const (c : ℝ)
    have h2 := h1.add (ih (n + 1))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · simp only [eval, scaleIndex]; push_cast; ring
    · simp only [eval, Pi.add_apply]; ring

/-- The derivative of `v p(v)`. -/
theorem hasDerivAt_mul_eval (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun v => v * eval p v) (eval (scaleIndex 1 p) x) x := by
  simpa using hasDerivAt_eval_aux p 0 x

/-- The polynomial `m^n p((a + d x) / m)` in `x`, where `n` is the number of coefficients of `p`. -/
def shift (m a d : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p =>
    add [c * m ^ (p.length + 1)] (add (smul a (shift m a d p)) (0 :: smul d (shift m a d p)))

theorem eval_shift {m : ℤ} (hm : 0 < m) (a d : ℤ) (p : List ℤ) (x : ℝ) :
    eval (shift m a d p) x = (m : ℝ) ^ p.length * eval p ((a + d * x) / m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  induction p with
  | nil => simp [shift, eval]
  | cons c p ih =>
    simp only [shift, eval, eval_add, eval_smul, ih, List.length_cons]
    push_cast
    field_simp
    ring

/-- The negative part of an integer. -/
def negPart : ℤ → ℤ
  | .ofNat _ => 0
  | .negSucc n => .negSucc n

/-- A lower bound for a polynomial on `[0, 1]`. -/
def low : List ℤ → ℤ
  | [] => 0
  | c :: p => c + negPart (low p)

theorem negPart_le (z : ℤ) : negPart z ≤ z ∧ negPart z ≤ 0 := by
  cases z with
  | ofNat n => simp [negPart]
  | negSucc n => simp only [negPart]; omega

theorem low_le {p : List ℤ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (low p : ℝ) ≤ eval p x := by
  induction p with
  | nil => simp [low, eval]
  | cons c p ih =>
    obtain ⟨h2, h3⟩ := negPart_le (low p)
    have h2' : (negPart (low p) : ℝ) ≤ low p := by exact_mod_cast h2
    have h3' : (negPart (low p) : ℝ) ≤ 0 := by exact_mod_cast h3
    simp only [low, eval]; push_cast
    nlinarith

/-- An integer is not negative. -/
def isNonneg : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem nonneg_of_isNonneg {z : ℤ} (h : isNonneg z = true) : 0 ≤ z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [isNonneg] at h

/-- The check that `p` is not negative from `a/m` to `b/m`, with cuts at the points of `bs`. -/
def nonnegOn (m : ℤ) (p : List ℤ) (a : ℤ) : List ℤ → ℤ → Bool
  | [], b => isNonneg (low (shift m a (b - a) p))
  | c :: bs, b => isNonneg (low (shift m a (c - a) p)) && nonnegOn m p c bs b

theorem eval_nonneg_piece {m a b : ℤ} {p : List ℤ} (hm : 0 < m)
    (h : isNonneg (low (shift m a (b - a) p)) = true) {v : ℝ} (h0 : (a : ℝ) / m ≤ v)
    (h1 : v ≤ (b : ℝ) / m) : 0 ≤ eval p v := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm'] at h0
  rw [le_div_iff₀ hm'] at h1
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ eval p ((a + (b - a : ℤ) * x) / m) := by
    intro x hx0 hx1
    have h2 : (0 : ℝ) ≤ low (shift m a (b - a) p) := by exact_mod_cast nonneg_of_isNonneg h
    have h3 := h2.trans (low_le (p := shift m a (b - a) p) hx0 hx1)
    rw [eval_shift hm] at h3
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  rcases eq_or_lt_of_le (h0.trans h1) with hab | hab
  · have h4 := key 0 le_rfl zero_le_one
    have h5 : ((a : ℝ) + (b - a : ℤ) * 0) / m = v := by
      rw [div_eq_iff hm'.ne']; linarith
    rwa [h5] at h4
  · have hd : (0 : ℝ) < b - a := by linarith
    have h4 := key ((v * m - a) / (b - a)) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).2 (by linarith))
    have h5 : ((a : ℝ) + (b - a : ℤ) * ((v * m - a) / (b - a))) / m = v := by
      push_cast; field_simp; ring
    rwa [h5] at h4

/-- The check is correct. -/
theorem eval_nonneg {m : ℤ} {p : List ℤ} (hm : 0 < m) (bs : List ℤ) {a b : ℤ}
    (h : nonnegOn m p a bs b = true) {v : ℝ} (h0 : (a : ℝ) / m ≤ v) (h1 : v ≤ (b : ℝ) / m) :
    0 ≤ eval p v := by
  induction bs generalizing a with
  | nil => exact eval_nonneg_piece hm h h0 h1
  | cons c bs ih =>
    simp only [nonnegOn, Bool.and_eq_true] at h
    rcases le_total v ((c : ℝ) / m) with hv | hv
    · exact eval_nonneg_piece hm h.1 h0 hv
    · exact ih h.2 hv

end HillasLimit.Cert
