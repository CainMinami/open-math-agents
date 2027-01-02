-- corrects: mo-264814
import Mathlib

/-!
MathOverflow 264814 asks what can be said about increasing integer sequences
with uniformly small prefix doubling. We give a characterization by coverings
across all pairs of prefix lengths. At equal lengths this gives a uniform
approximate subgroup property for the difference sets. A natural number
suffices for the unspecified absolute constant by rounding up.
https://mathoverflow.net/questions/264814
-/

namespace OMA.S_mo_264814_c2
open scoped Pointwise

/-- The first n terms, indexed starting at zero. -/
def initial (X : ℕ → ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.range n).image X

def differences (X : ℕ → ℤ) (n : ℕ) : Finset ℤ :=
  initial X n - initial X n

/-- Uniform doubling is equivalent to covering the sum of two copies of
the larger difference set by at most C m/n translates of the smaller one. -/
theorem main : ∀ X : ℕ → ℤ, StrictMono X →
    ((∃ k : ℕ, ∀ n : ℕ, 0 < n →
      (initial X n + initial X n).card < k * n) ↔
    (∃ C : ℕ, ∀ n m : ℕ, 0 < n → n ≤ m →
      ∃ F : Finset ℤ, F.card * n ≤ C * m ∧
        differences X m + differences X m ⊆ F + differences X n)) := by sorry

end OMA.S_mo_264814_c2
