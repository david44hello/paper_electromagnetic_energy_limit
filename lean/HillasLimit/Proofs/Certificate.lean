-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HillasLimit.Proofs.ProfileParam
import HillasLimit.Proofs.CertData

/-!
# Upper bounds for the constant

Step 8 in the proof of Proposition 2.5, with exact arithmetic.
-/

@[expose] public section

namespace HillasLimit

open Set

theorem limitConstant_le_of_le_one {β : ℝ} (hβ : 0 < β) (h1 : β ≤ 1) :
    limitConstant β ≤ 1012 / 1000 * (1 + 2 * β) := by
  have h0 : (0 : ℝ) * (1 + β) ≤ 20 * β := by linarith
  have h10 : 20 * β ≤ 10 * (1 + β) := by linarith
  rcases le_total (20 * β) (2 * (1 + β)) with h2 | h2
  · exact Cert.cell₁_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₁])
      (by norm_num [Cert.cell₁]) hβ h0 h2
  rcases le_total (20 * β) (4 * (1 + β)) with h4 | h4
  · exact Cert.cell₂_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₂])
      (by norm_num [Cert.cell₂]) hβ h2 h4
  rcases le_total (20 * β) (6 * (1 + β)) with h6 | h6
  · exact Cert.cell₃_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₃])
      (by norm_num [Cert.cell₃]) hβ h4 h6
  rcases le_total (20 * β) (8 * (1 + β)) with h8 | h8
  · exact Cert.cell₄_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₄])
      (by norm_num [Cert.cell₄]) hβ h6 h8
  rcases le_total (20 * β) (9 * (1 + β)) with h9 | h9
  · exact Cert.cell₅_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₅])
      (by norm_num [Cert.cell₅]) hβ h8 h9
  · exact Cert.cell₆_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₆])
      (by norm_num [Cert.cell₆]) hβ h9 h10

theorem limitConstant_le {β : ℝ} (hβ : 0 < β) : limitConstant β ≤ 1057 / 1000 * (1 + 2 * β) := by
  rcases le_total β 1 with h1 | h1
  · refine (limitConstant_le_of_le_one hβ h1).trans ?_
    gcongr; norm_num
  have h10 : 10 * (1 + β) ≤ 20 * β := by linarith
  have h20 : 20 * β ≤ 20 * (1 + β) := by linarith
  rcases le_total (20 * β) (12 * (1 + β)) with h12 | h12
  · exact Cert.cell₇_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₇])
      (by norm_num [Cert.cell₇]) hβ h10 h12
  rcases le_total (20 * β) (14 * (1 + β)) with h14 | h14
  · exact Cert.cell₈_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₈])
      (by norm_num [Cert.cell₈]) hβ h12 h14
  rcases le_total (20 * β) (16 * (1 + β)) with h16 | h16
  · exact Cert.cell₉_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₉])
      (by norm_num [Cert.cell₉]) hβ h14 h16
  rcases le_total (20 * β) (18 * (1 + β)) with h18 | h18
  · exact Cert.cell₁₀_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₁₀])
      (by norm_num [Cert.cell₁₀]) hβ h16 h18
  rcases le_total (20 * β) (19 * (1 + β)) with h19 | h19
  · exact Cert.cell₁₁_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₁₁])
      (by norm_num [Cert.cell₁₁]) hβ h18 h19
  · exact Cert.cell₁₂_valid.bound_real rfl rfl (by decide) (by norm_num) (by norm_num [Cert.cell₁₂])
      (by norm_num [Cert.cell₁₂]) hβ h19 h20

/-- A simple bound for `β ≤ 1`. -/
theorem limitConstant_le_four {β : ℝ} (hβ : 0 < β) (h1 : β ≤ 1) : limitConstant β ≤ 4 := by
  linarith [limitConstant_le_of_le_one hβ h1]

end HillasLimit
