-- corrects: arxiv-2110.02654
import Mathlib

/-!
A dual version of Huppert's rho-sigma conjecture for character codegrees, https://arxiv.org/abs/2110.02654
Author: Alexander Moretó

Question (abstract): "we conjecture that if k is a positive integer such that for any prime p the number of
character codegrees of a finite group G that are divisible by p is at most k, then the number of prime
divisors of |G| is bounded in terms of k."

Partial answer: `main` proves, for every finite group G satisfying the hypothesis with k,
(1) the number r of primes dividing |G/G'| satisfies 2^(r-1) ≤ k, without any further assumption on G;
(2) if G is nilpotent, the number r of primes dividing |G| satisfies 2^(r-1) ≤ k, that is r ≤ 1 + log_2 k;
(3) the bound in (2) is attained for every r ≥ 1 by a finite cyclic group with exactly r prime divisors.
For solvable groups the paper proves the conjecture with a weaker explicit bound. Groups that are not
nilpotent are not treated here beyond (1). (For arbitrary finite groups the conjecture as quoted is false: the
simple groups SL_2(2^m) have only four codegrees but unboundedly many prime divisors. So some restriction on G
is needed; this remark is not proved here.)

The codegree of an irreducible complex character of degree d is [G : ker] / d; `codegrees G` is the set of
these numbers, taken over irreducible matrix representations. The parent statement asserted linear bounds for
all finite groups. We did not check whether the sharp nilpotent bound is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2110_02654_c2

/-- The set of character codegrees `[G : ker χ] / χ(1)` of `G`. -/
def codegrees (G : Type) [Group G] : Set ℕ :=
  {q | ∃ d : ℕ, 0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    Representation.IsIrreducible ρ ∧ q * d = (MonoidHom.ker ρ).index}

/-- For every prime `p`, at most `k` codegrees of `G` are divisible by `p`. -/
def AtMostDivisible (G : Type) [Group G] (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → {q ∈ codegrees G | p ∣ q}.ncard ≤ k

theorem main :
    (∀ (G : Type) [Group G] [Finite G] (k : ℕ), 0 < k → AtMostDivisible G k →
      2 ^ ((Nat.card (Abelianization G)).primeFactors.card - 1) ≤ k) ∧
    (∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (k : ℕ), 0 < k → AtMostDivisible G k →
      2 ^ ((Nat.card G).primeFactors.card - 1) ≤ k) ∧
    (∀ r : ℕ, 0 < r → ∃ (G : Type) (_ : Group G), Finite G ∧ IsCyclic G ∧
      (Nat.card G).primeFactors.card = r ∧ AtMostDivisible G (2 ^ (r - 1))) := by sorry

end OMA.S_arxiv_2110_02654_c2
