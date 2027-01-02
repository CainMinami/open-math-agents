-- corrects: oeis-a321487
import Mathlib

/-!
# A321487 and the subsequence conjecture
https://oeis.org/A321487 refers to the conjecture at https://oeis.org/A267999
(proved by Robert Israel). We state the full inclusion and characterize
the exceptions to semiprimality along that subsequence.
-/
namespace OMA.S_oeis_a321487_c2

def A267999 (n : ℕ) : Prop := 1 < n ∧ Nat.Coprime n (2 ^ n - 2)

def A121707 (n : ℕ) : Prop := 1 < n ∧ n ^ 3 ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n

def A321487 (n : ℕ) : Prop := A121707 n ∧ n.primeFactorsList.length ≠ 2

theorem main : ∀ n : ℕ, A267999 n →
    A121707 n ∧ (A321487 n ↔ n.primeFactorsList.length ≠ 2) := by sorry

end OMA.S_oeis_a321487_c2
