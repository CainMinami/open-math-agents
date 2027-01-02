import OMAStatements.S_oeis_a071256_c2
import Mathlib

/-!
# Reduction oeis-a071256-c2.R1

The statement is a conjunction of 3 separate claims. They are split into `H1`..`H3`, each
a claim of the statement, unchanged, so that each can be attacked on its own.
-/

namespace OMA.R_oeis_a071256_c2_R1

open OMA.S_oeis_a071256_c2
open Filter

/-- Claim 1 of the statement. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (candidates n).Nonempty

/-- Claim 2 of the statement. -/
def H2 : Prop :=
  IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2)

/-- Claim 3 of the statement. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ C < 1 ∧ limsup (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop = C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a071256_c2.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a071256_c2_R1
