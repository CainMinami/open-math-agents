-- corrects: oeis-a362465
import Mathlib

namespace OMA.S_oeis_a362465_c2

/-!
OEIS A362465 allows primes larger than the target. We give an unconditional
bound for the minimum on the whole domain, characterize the two-term case,
and state the OEIS uniqueness conclusion under the gap hypothesis implied
by Polignac's conjecture. For this implication one occurrence per gap suffices.
-/

noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Every prime in one consecutive block is used exactly once, with either sign. -/
def IsSignedConsecPrimeSum (n : ℤ) (k : ℕ) : Prop :=
  ∃ i : ℕ, ∃ s : Fin k → ℤ, (∀ j, s j = 1 ∨ s j = -1) ∧
    ∑ j : Fin k, s j * (prime (i + j.val) : ℤ) = n

noncomputable def a (n : ℤ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ IsSignedConsecPrimeSum n k}

theorem main :
    (∀ n : ℤ, 2 ≤ a n ∧ IsSignedConsecPrimeSum n (a n) ∧
      a n ≤ max 6 (Nat.sqrt (n.natAbs + 11) + 2)) ∧
    (∀ n : ℕ, 0 < n → Even n → (a n = 2 ↔
      ∃ i : ℕ, prime (i + 1) = prime i + n ∨ prime i + prime (i + 1) = n)) ∧
    a 3 = 4 ∧
    ((∀ d : ℕ, 0 < d → Even d → ∃ i : ℕ, prime (i + 1) = prime i + d) →
      ∀ n : ℕ, a n = 4 ↔ n = 3) := by sorry

end OMA.S_oeis_a362465_c2
