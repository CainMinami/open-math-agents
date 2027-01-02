-- corrects: oeis-a288915
import Mathlib

namespace OMA.S_oeis_a288915_c2

/-- Dickson's conjecture for finite families of positive linear forms. -/
def Dickson : Prop :=
  ∀ (s : Finset ℕ) (a b : ℕ → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ∈ s, ¬ p ∣ a i * t + b i) →
    ∀ N : ℕ, ∃ t ≥ N, ∀ i ∈ s, (a i * t + b i).Prime

/-- The two excluded primes delimit a full run in the ordered primes modulo six.
Its cardinality is a term of A288915. -/
def RunLength (n : ℕ) : Prop :=
  ∃ l r c : ℕ, l.Prime ∧ r.Prime ∧ l < r ∧ l % 6 ≠ c ∧ r % 6 ≠ c ∧
    (∀ p : ℕ, p.Prime → l < p → p < r → p % 6 = c) ∧
    ((Finset.Ioo l r).filter Nat.Prime).card = n ∧ 0 < n

theorem main : Dickson → ∀ N : ℕ, ∃ n > N, RunLength n := by sorry

end OMA.S_oeis_a288915_c2
