-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Existence of solutions for a bounded right side with a Lipschitz constant
-/

@[expose] public section

namespace HillasLimit

open Set
open scoped NNReal

/-- If the right side is bounded and has one Lipschitz constant, there is a solution on the whole
interval `[0, T]` (Picard and Lindelöf). -/
theorem exists_solution_of_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F → F} {K M : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (lip : ∀ t ∈ Icc 0 T, LipschitzWith K (f t))
    (cont : ∀ z, ContinuousOn (fun t => f t z) (Icc 0 T))
    (bounded : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z‖ ≤ M) (z₀ : F) :
    ∃ g : ℝ → F, g 0 = z₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt g (f t (g t)) (Icc 0 T) t := by
  have h : IsPicardLindelof f (tmin := 0) (tmax := T) ⟨0, left_mem_Icc.2 hT⟩ z₀
      (M * Real.toNNReal T) 0 M K :=
    { lipschitzOnWith := fun t ht => (lip t ht).lipschitzOnWith
      continuousOn := fun z _ => cont z
      norm_le := fun t ht z _ => bounded t ht z
      mul_max_le := by
        simp [hT] }
  obtain ⟨g, h0, hg⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨g, h0, hg⟩

end HillasLimit
