-- corrects: mo-402208
import Mathlib

/-!
Source https://mathoverflow.net/questions/402208
We use the global cutoff f(N) from the sieve definition. Squaring gives
exact natural-number comparisons with 6√N and √N. We interpret "vast
majority" as a vanishing fraction lost when there are infinitely many
twin primes, and include the requested conditional growth separately.
-/

namespace OMA.S_mo_402208_c2

open Filter

def twins (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => (6*n - 1).Prime ∧ (6*n + 1).Prime

def survivors (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n =>
    ∀ p ∈ Finset.Icc 5 (6*N), p.Prime → p^2 ≤ 36*N →
      n % p ≠ (p+3)/6 ∧ n % p ≠ p - (p+3)/6

theorem main :
    (∀ N : ℕ, 1 ≤ N → ∀ n ∈ twins N,
      (N < n^2 → n ∈ survivors N) ∧ (n^2 < N → n ∉ survivors N)) ∧
    (∀ N : ℕ, survivors N ⊆ twins N) ∧
    (Set.Infinite {n : ℕ | (6*n - 1).Prime ∧ (6*n + 1).Prime} →
      Tendsto (fun N => (((twins N) \ (survivors N)).card : ℝ) / (twins N).card)
        atTop (nhds 0) ∧
      Tendsto (fun N => (survivors N).card) atTop atTop) := by sorry

end OMA.S_mo_402208_c2
