import OMAStatements.S_oeis_a160218_c2
import Mathlib

/-!
# Reduction oeis-a160218-c2.R1

The statement is a conjunction of 2 separate claims. They are split into `H1`..`H2`, each
a claim of the statement, unchanged, so that each can be attacked on its own.
-/

namespace OMA.R_oeis_a160218_c2_R1

open OMA.S_oeis_a160218_c2

/-- Claim 1 of the statement. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → (b i).Prime → (b j).Prime → b i < b j

/-- Claim 2 of the statement. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ i, 1 ≤ i ∧ b i = p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160218_c2.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a160218_c2_R1
