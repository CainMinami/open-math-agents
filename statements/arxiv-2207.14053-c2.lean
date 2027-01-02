-- corrects: arxiv-2207.14053
import Mathlib

/-!
# Distribution of the slopes of the prime values of a binary form

Source: Ivan Horozov, Nickola Horozov and Zouberou Sayibou, *Distribution of primes represented by
polynomials and Multiple Dedekind zeta functions*, https://arxiv.org/abs/2207.14053v1, Section 4,
Conjecture 4.1 with Lemma 4.2; the same conjecture as a limit of quotients is Conjecture 2.1.

Quote: "Consider primes p less than M of the type p = f(a, b), where f is an irreducible
homogeneous polynomial over Z. Assume a and b are positive. For a given value of T consider all a
and b such that f(a, b) is a prime and 0 < b/a < T. If we fix M (large) and we let T vary, then the
distribution of the number of such primes is given by" the integral of `f(1, t)^(-2/n)` over
`0 < t < T`, up to a constant (Lemma 4.2).

**The printed form fails.** The paper only asks that `f` is irreducible. The irreducible form
`6a³ + 3a²b + 3ab² + 2b³` has only even values, so it has at most one prime value, `2`. Both counts
are then bounded, and their quotient does not have to tend to the quotient of the integrals. The
disproof of the previous version used only this.

**The repaired form is ours, not the paper's.** One hypothesis is added: no prime number divides
all the values of `f`. This is the standard necessary condition for a polynomial to take infinitely
many prime values. The paper does not state it. Nothing else is changed.

Notes.
* A form of degree `n` is given by its dehomogenization `p(Y) = f(1, Y)`. If the degree of `p` is
  below `n` then `X` divides `f`, and the only irreducible cases are `X` and `-X`.
* The distribution is a limit of quotients of two counts, as in Conjecture 2.1, so that no
  normalization constant is needed.
* Slopes with `f(1, t) ≤ 0` do not count, as in the domain `f(x, y) ≥ 1` of Lemma 4.2. If the
  integral up to `T₀` diverges, its value in Lean is `0` and the statement asks nothing.
-/

namespace OMA.S_arxiv_2207_14053_c2

open Filter MeasureTheory Polynomial Set
open scoped Topology Interval

/-- The value `f(a, b)` of the form of degree `n` with `f(1, Y) = p(Y)`. -/
def binaryValue (n : ℕ) (p : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), p.coeff i * a ^ (n - i) * b ^ i

/-- The number of pairs of positive integers of slope below `T` with a prime value below `M`. -/
noncomputable def primeCount (n : ℕ) (p : ℤ[X]) (M : ℕ) (T : ℝ) : ℕ :=
  {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
    (binaryValue n p x.1 x.2).toNat.Prime ∧
    (binaryValue n p x.1 x.2).toNat < M ∧ (x.2 : ℝ) / x.1 < T}.ncard

/-- The density `f(1, t)^(-2/n)` of Lemma 4.2. -/
noncomputable def slopeWeight (n : ℕ) (p : ℤ[X]) (t : ℝ) : ℝ :=
  if 0 < p.eval₂ (Int.castRingHom ℝ) t then
    p.eval₂ (Int.castRingHom ℝ) t ^ (-(2 : ℝ) / n)
  else 0

noncomputable def slopeMass (n : ℕ) (p : ℤ[X]) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, slopeWeight n p t

/-- Conjecture 4.1 of arXiv:2207.14053, for forms whose values have no common prime divisor. -/
theorem main : ∀ (n : ℕ) (p : ℤ[X]), 0 < n →
    ((Irreducible p ∧ p.natDegree = n) ∨ (n = 1 ∧ IsUnit p)) →
    (∀ q : ℕ, q.Prime → ∃ a b : ℤ, ¬ (q : ℤ) ∣ binaryValue n p a b) →
    ∀ T T₀ : ℝ, 0 < T → T < T₀ → 0 < slopeMass n p T₀ →
    Tendsto (fun M : ℕ ↦ (primeCount n p M T : ℝ) / primeCount n p M T₀)
      atTop (𝓝 (slopeMass n p T / slopeMass n p T₀)) := by
  sorry

end OMA.S_arxiv_2207_14053_c2
