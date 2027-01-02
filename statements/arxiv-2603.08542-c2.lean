-- corrects: arxiv-2603.08542
import Mathlib

/-!
# Net flow of a bijection of the integers: finiteness at one cut gives conservation at all cuts

Source: https://arxiv.org/abs/2603.08542, Proposition 2.12 and the flow indexing of the exact
matching model in d = 1 (Zhou Fan, Timothy L. H. Wee, Kaylee Y. Yang).
Credit: @pankajarm

This is a background result; the site question (local approximation and infinite-volume limits
in dimensions d ≥ 2) is not covered, nor is the probabilistic part of Proposition 2.12. For a
bijection π of ℤ and a cut a, L_a counts the i ≤ a with π(i) > a and R_a the i > a with
π(i) ≤ a. `main` proves: if L_a and R_a are finite for one cut a, then they are finite for every
cut b, and the net flow L_b - R_b equals L_a - R_a.
-/

namespace OMA.S_arxiv_2603_08542_c2

/-- The indices `i ≤ a` matched by `π` to some `j > a`. -/
def leftSet (π : ℤ → ℤ) (a : ℤ) : Set ℤ := {i | i ≤ a ∧ a < π i}

/-- The indices `i > a` matched by `π` to some `j ≤ a`. -/
def rightSet (π : ℤ → ℤ) (a : ℤ) : Set ℤ := {i | a < i ∧ π i ≤ a}

/-- `L_a(π)`. -/
noncomputable def L (π : ℤ → ℤ) (a : ℤ) : ℕ := (leftSet π a).ncard

/-- `R_a(π)`. -/
noncomputable def R (π : ℤ → ℤ) (a : ℤ) : ℕ := (rightSet π a).ncard

theorem main :
    ∀ π : ℤ → ℤ, Function.Bijective π → ∀ a : ℤ,
      (leftSet π a).Finite → (rightSet π a).Finite →
      ∀ b : ℤ, ((leftSet π b).Finite ∧ (rightSet π b).Finite) ∧
        (L π b : ℤ) - (R π b : ℤ) = (L π a : ℤ) - (R π a : ℤ) := by
  sorry

end OMA.S_arxiv_2603_08542_c2
