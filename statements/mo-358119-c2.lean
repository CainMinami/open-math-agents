-- corrects: mo-358119
import Mathlib

/-!
MathOverflow 358119. A set in [0,n] containing both endpoints represents
one strictly increasing tuple by sorting. All lengths are counted together.
The right hand side is executable and uses only bounded residue tests.
-/
namespace OMA.S_mo_358119_c2

def Adm (S : Finset ℕ) : Prop :=
  ¬ ∃ q : ℕ, q.Prime ∧ ∀ p : ℕ, p.Prime → q ≤ p → q ∣ ∏ h ∈ S, (p + h)

def count (n : ℕ) : ℕ :=
  ((Finset.range (n+1)).powerset.filter fun S =>
    0 ∈ S ∧ n ∈ S ∧ ∀ q ∈ Finset.range (n+2), Nat.Prime q →
      ∃ r ∈ Finset.range q, ∀ h ∈ S, ¬ q ∣ r + h).card

open Classical in
theorem main : ∀ n : ℕ, 0 < n →
    ((Finset.range (n+1)).powerset.filter fun S =>
      0 ∈ S ∧ n ∈ S ∧ Adm S).card = count n := by sorry

end OMA.S_mo_358119_c2
