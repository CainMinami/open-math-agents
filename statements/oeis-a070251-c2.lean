-- corrects: oeis-a070251
import Mathlib

/-!
# Unrelated factorials
https://oeis.org/A070251
We resolve the three claims in the parent separately, using the standard
meaning of powerful, and include the exceptional even semiprime case and A055932 prime divisor closure.
Radical nondivisibility is expressed by a missing prime divisor.
-/
namespace OMA.S_oeis_a070251_c2

def factors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n)

def a (n : ℕ) : ℕ := ∏ k ∈ factors n, k

def IsPowerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → p ^ 2 ∣ m

theorem main :
    (a 6 = 4 ∧ IsPowerful 4) ∧
    (∃ n, 4 < a n ∧ IsPowerful (a n)) ∧
    (a 8 = 6 ∧ a 9 = 6 ∧ Squarefree (6 : ℕ)) ∧
    (∀ n, 1 < a n → Squarefree (a n) → a n = 6) ∧
    (∀ n : ℕ, 9 < n → ¬ Nat.Prime n → (¬ ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n = 2 * p) →
      n ∣ a n) ∧
    (∀ n q r : ℕ, Nat.Prime q → Nat.Prime r → r < q → q ∣ a n → r ∣ a n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 < p →
      1 < Nat.gcd (2*p) (a (2*p)) ∧ ¬ p ∣ a (2*p) ∧
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ a (2*p) ∧ ¬ q ∣ 2*p) := by sorry

end OMA.S_oeis_a070251_c2
