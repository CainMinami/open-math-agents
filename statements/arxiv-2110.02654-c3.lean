-- corrects: arxiv-2110.02654-c2
import Mathlib

/-!
The uniform prime-divisor bound from the abstract of https://arxiv.org/abs/2110.02654.

The bounds for abelianizations and nilpotent groups in arxiv-2110.02654-c2 leave
open whether the number of distinct primes dividing the order of an arbitrary
finite group admits a bound depending only on the per-prime number of distinct
codegrees. The conjecture in the abstract allows an arbitrary function of that
number. The solvable-group bound in Theorem B is a separate result.

The representation-based definition of codegrees comes from arxiv-2110.02654-c2.
-/

namespace OMA.S_arxiv_2110_02654_c3

/-- The distinct integers `[G : ker ρ] / d` for irreducible complex representations of degree `d`. -/
def codegrees (G : Type) [Group G] : Set ℕ :=
  {q | ∃ d : ℕ, 0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    Representation.IsIrreducible ρ ∧ q * d = ρ.ker.index}

/-- For each prime, count the distinct codegree values it divides. -/
def AtMostDivisible (G : Type) [Group G] (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → {q ∈ codegrees G | p ∣ q}.ncard ≤ k

theorem main :
    ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G] (k : ℕ),
      0 < k → AtMostDivisible G k → (Nat.card G).primeFactors.card ≤ f k := by
  sorry

end OMA.S_arxiv_2110_02654_c3
