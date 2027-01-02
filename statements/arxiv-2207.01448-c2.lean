-- corrects: arxiv-2207.01448
import Mathlib

/-!
The Binary Enots Wolley Sequence, https://arxiv.org/abs/2207.01448 (Nathan Nichols).

Question: "It is an open conjecture that the Enots Wolley sequence is surjective onto" the eligible numbers
(for the prime-factor sequence A336957 these are the numbers with at least two distinct prime factors, the
analog of binary weight at least 2), apart from the initial terms 1 and 2.

Partial answer: `main` proves that the greedy Enots Wolley sequence exists and is unique, and the easy
inclusion: every term from the third one on has at least two distinct prime factors. Surjectivity onto
these numbers, the open part, is not covered.
Model: the sequence is given, with 0-based indices, by the greedy form of the paper's Theorem 1 transported
from binary digits to prime factors: `a 0 = 1`, `a 1 = 2`, and `a i` (for `i ≥ 2`) is the least positive
number not yet used that shares a prime factor with `a (i-1)`, is coprime to `a (i-2)` and has a prime factor
not dividing `a (i-1)`. This inclusion is a standard observation.
The parent stated the paper's Theorem 3 on the binary analogue, not the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2207_01448_c2

/-- `k` is an admissible value at position `i`. -/
def Candidate (a : ℕ → ℕ) (i k : ℕ) : Prop :=
  2 ≤ i ∧ 0 < k ∧ ¬ Nat.Coprime k (a (i - 1)) ∧ Nat.Coprime k (a (i - 2)) ∧
    ∃ p, p.Prime ∧ p ∣ k ∧ ¬ p ∣ a (i - 1)

/-- The greedy characterization of the Enots Wolley sequence. -/
def IsEnotsWolley (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ Function.Injective a ∧ (∀ i, 0 < a i) ∧
    (∀ i, 2 ≤ i → Candidate a i (a i)) ∧
    ∀ i k, Candidate a i k → (∀ j < i, a j ≠ k) → a i ≤ k

theorem main : (∃! a : ℕ → ℕ, IsEnotsWolley a) ∧
    ∀ a : ℕ → ℕ, IsEnotsWolley a → ∀ i, 2 ≤ i → 2 ≤ (a i).primeFactors.card := by sorry

end OMA.S_arxiv_2207_01448_c2
