-- corrects: mse-4013811
import Mathlib

/-!
A combinatorial sieve for a specific setup
https://math.stackexchange.com/questions/4013811

The finite set encodes the distinct primes in increasing order. Requiring
2 * p ≤ N for every member is equivalent to the bound at the largest prime.
The interval starts at M (the source's M + 1), with offsets from 0 to N - 1.
-/

namespace OMA.S_mse_4013811_c2

def sifted (p : ℕ) (x : ZMod p) : Prop :=
  let m : ZMod p := ↑((p + 1) / 6 : ℕ)
  x = m ∨ x = -m

theorem main :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ P : Finset ℕ, n₀ ≤ P.card →
      (∀ p ∈ P, p.Prime ∧ 5 ≤ p) →
      ∀ (M : ℤ) (N : ℕ), (∀ p ∈ P, 2 * p ≤ N) →
        ∃ i : ℕ, i < N ∧ ∀ p ∈ P, ¬ sifted p ((M + (i : ℤ) : ℤ) : ZMod p) := by
  sorry

end OMA.S_mse_4013811_c2
