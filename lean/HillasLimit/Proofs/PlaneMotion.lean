-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.SmoothMotion
public import HillasLimit.Proofs.WholeFlight

/-!
# Theorem 2.4 in units with `q = c = B = R = 1`
-/

@[expose] public section

namespace HillasLimit

open Set MeasureTheory Filter
open scoped Topology ContDiff

/-- The result in these units: from the momentum `p < 1` to at least the momentum `K(β) - η`, in a ball
of radius `1 + η`, with a smooth field. -/
theorem exists_smooth_planeMotion {μ β η p : ℝ} (hμ : 0 ≤ μ) (hβ : 0 < β) (hη : 0 < η) (hp : 0 < p)
    (hp' : p < 1) :
    ∃ (X P ε : ℝ → ℂ) (T : ℝ), IsPlaneMotion μ β X P ε T ∧ ContDiff ℝ ∞ ε ∧ ‖P 0‖ = p ∧
      limitConstant β - η ≤ ‖P T‖ ∧ ∀ t ∈ Icc 0 T, ‖X t - 1‖ ≤ 1 + η := by
  obtain ⟨X₁, P₁, ε₁, r, a, b, h1, hX1, ha, hb⟩ := exists_flight hβ (half_pos hη) hp hp'
  obtain ⟨X₂, P₂, ε₂, T, h2, h20, h2T, hX2⟩ := h1.exists_planeMotion hμ hβ
  obtain ⟨X, P, ε, h3, hs, -, h30, hclose⟩ := h2.exists_smooth hμ (half_pos hη)
  have hK : 0 < limitConstant β := massConstant_pos one_pos hβ
  refine ⟨X, P, ε, T, h3, hs, by rw [h30, h20, ha], ?_, fun t ht => ?_⟩
  · have h4 := (hclose T (right_mem_Icc.2 h2.nonneg)).2
    have h5 : ‖P₂ T‖ = limitConstant β := by
      rw [h2T, hb, norm_mul, norm_flightDir, mul_one, Complex.norm_real, Real.norm_of_nonneg hK.le]
    have h6 := norm_sub_norm_le (P₂ T) (P T)
    rw [norm_sub_rev] at h6
    linarith
  · obtain ⟨s, hs, hst⟩ := hX2 t ht
    have h4 := (hclose t ht).1
    have h5 := hX1 s hs
    have h6 : X t - 1 = (X t - X₂ t) + (X₁ s - 1) := by rw [hst]; ring
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    linarith

end HillasLimit
