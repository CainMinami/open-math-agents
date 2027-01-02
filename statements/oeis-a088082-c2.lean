-- corrects: oeis-a088082
import Mathlib

/-!
OEIS A088082 (Amarnath Murthy), https://oeis.org/A088082
The entries are indices in A088081 (offset 1). Offset 0 of A088082
only numbers the entries of the list, which starts with 1, 3, 5, 6.
Quantifying over ordered prime values up to p enumerates exactly the
pairs of prime indices i < j ≤ k for p = prime(k).
-/

namespace OMA.S_oeis_a088082_c2

def Covers (p n : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ n →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ b ≤ p ∧ r ∣ b - a

/-- The value of A088081 at index n is p. -/
def Value (n p : ℕ) : Prop :=
  IsLeast {x : ℕ | x.Prime ∧ Covers x n} p

def InA088082 (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ p q : ℕ, Value n p ∧ Value (n + 1) q ∧ p < q

theorem main : ∀ n : ℕ, InA088082 n → (n + 1).Prime := by sorry

end OMA.S_oeis_a088082_c2
