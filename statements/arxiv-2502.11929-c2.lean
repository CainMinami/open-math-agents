-- corrects: arxiv-2502.11929
import Mathlib

/-!
Prime divisors of the orbit of n under x ↦ x² − 1, https://arxiv.org/abs/2502.11929
Credit: @pankajarm
P(n) is the set of primes dividing some term of n, n² − 1, (n² − 1)² − 1, … and S is the set of
n ≥ 2 not of the form m² − 1 with m ≥ 2. The question is whether P is injective on S.
This is a partial answer: it proves that P is injective on S ∩ [2, 10] (the case X = 10 of
Theorem 3.2 of Penkov and Stoll), together with their Proposition 2.3 (every P(n) is infinite)
and the part {2, 3, 7, 23} ⊆ P(n) of their Lemma 1.3 (primes that never separate). Injectivity
on all of S is not covered.
-/

namespace OMA.S_arxiv_2502_11929_c2

/-- The `k`-th term `aₖ(n)` of the orbit `n, n² − 1, (n² − 1)² − 1, …`. -/
def orbit (n k : ℕ) : ℕ := (fun x => x ^ 2 - 1)^[k] n

/-- `P(n)`: the primes dividing some term of the orbit of `n`. -/
def primeSet (n : ℕ) : Set ℕ := {p | p.Prime ∧ ∃ k, p ∣ orbit n k}

/-- The integers `n ≥ 2` that are not of the form `m² − 1` with `m ≥ 2`. -/
def S : Set ℕ := {n | 2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → n ≠ m ^ 2 - 1}

theorem main :
    (∀ n : ℕ, 2 ≤ n → (primeSet n).Infinite) ∧
    (∀ n : ℕ, 2 ≤ n → ({2, 3, 7, 23} : Set ℕ) ⊆ primeSet n) ∧
    (∀ n₁ n₂ : ℕ, n₁ ∈ S → n₂ ∈ S → n₁ ≤ 10 → n₂ ≤ 10 →
      primeSet n₁ = primeSet n₂ → n₁ = n₂) := by
  sorry

end OMA.S_arxiv_2502_11929_c2
