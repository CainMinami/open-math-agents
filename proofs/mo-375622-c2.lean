import OMAStatements.S_mo_375622_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-375622-c2.lean (declaration OMA.S_mo_375622_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Both identities are equalities of words in the free group on x₁, x, y, y₁: after
-- free cancellation each side of the first is x⁻¹ x₁⁻¹ y⁻¹ x₁ x y, and each side of the second
-- is x⁻¹ y⁻¹ y₁⁻¹ x y₁ y. The tactic `group` performs this normalisation.

theorem OMA.solution : type_of% @OMA.S_mo_375622_c2.main := by
  intro G _ x₁ x y y₁
  exact ⟨by group, by group⟩
