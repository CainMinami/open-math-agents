-- corrects: oeis-a178984
import Mathlib

/-!
# A178984: termination and search length for the least prime summand

Source: https://oeis.org/A178984 (Lei Zhou, PARI program by Michel Marcus,
OEIS Foundation, CC BY-SA 4.0). Parent formalization by @Solitude1312.

The entry asks for the smallest prime p such that prime(n) + 1 - p is prime,
starting at n = 3. We formulate its conditional well-definedness claim for
the entry's successive-prime search. We additionally show that the number
of trials cannot be bounded independently of the input, even on a tail.
-/

namespace OMA.S_oeis_a178984_c2

def binaryGoldbach : Prop :=
  ∀ t : ℕ, 2 < t → Even t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = t

/-- The source uses one-based indexing. -/
noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

def candidates (n : ℕ) : Set ℕ := {p | p.Prime ∧ (primeAt n + 1 - p).Prime}

/-- Run the PARI loop for at most k trials, beginning with 2.
Once a trial succeeds the result persists. `none` means the budget ran out. -/
noncomputable def search (n : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    match search n k with
    | some p => some p
    | none =>
      let q := Nat.nth Nat.Prime k
      if (primeAt n + 1 - q).Prime then some q else none

theorem main :
    (binaryGoldbach → ∀ n : ℕ, 3 ≤ n →
      ∃ p, search n (n - 1) = some p ∧ IsLeast (candidates n) p) ∧
    (∀ k N : ℕ, ∃ n : ℕ, 3 ≤ n ∧ N ≤ n ∧ search n k = none) := by sorry

end OMA.S_oeis_a178984_c2
