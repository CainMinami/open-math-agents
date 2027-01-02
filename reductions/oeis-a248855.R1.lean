import OMAStatements.S_oeis_a248855
import Mathlib

/-!
# Reduction oeis-a248855.R1

The two claims for each `d` are separated: `H1` is the infinitude of the pair starts, `H2` the
eventual inequality `pairPrime d (k+1) ^ k ≤ pairPrime d k ^ (k+1)`.
-/

namespace OMA.R_oeis_a248855_R1

open OMA.S_oeis_a248855

/-- For every `d` there are infinitely many pair starts. -/
def H1 : Prop :=
  ∀ d : ℕ, (pairStarts d).Infinite

/-- For every `d` the inequality holds from some `m > 0` on. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m ≤ k →
    pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248855.main := by
  intro h1 h2 d
  exact ⟨h1 d, h2 d⟩

end OMA.R_oeis_a248855_R1
