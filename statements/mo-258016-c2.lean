-- corrects: mo-258016
import Mathlib

/-!
# Exact probability for products with enough distinct prime factors

MathOverflow 258016, first boxed question. Independent uniform draws from
[1,N] are encoded by z i + 1, with z i in range N. Repetitions are allowed.
The right side uses only injections into the primes up to N and arithmetic,
without enumerating the sample tuples.
-/

namespace OMA.S_mo_258016_c2

open Finset

def successful (k N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => range N).filter fun z =>
    ∀ S : Finset (Fin k), S.card ≤ (∏ i ∈ S, (z i + 1)).primeFactors.card

def assignments (k N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => (range (N + 1)).filter Nat.Prime).filter
    Function.Injective

/-- Each nonempty family of assignments contributes a signed product of
counts of multiples, one for each coordinate. Division inside the product
is natural number division. -/
theorem main : ∀ k N : ℕ, 1 ≤ k → 1 ≤ N →
    ((successful k N).card : ℚ) / (N : ℚ) ^ k =
      ((∑ T : (assignments k N).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (T.val.card + 1) *
          (↑(∏ i : Fin k, N / T.val.lcm (fun f => f i)) : ℤ)) : ℚ) / (N : ℚ) ^ k := by
  sorry

end OMA.S_mo_258016_c2
