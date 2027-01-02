-- corrects: arxiv-2606.26440
import Mathlib

/-!
# The exponent 1/2 + 1/ℓ^k for the bias of Gauss sums over prime polynomials is best possible

Source: https://arxiv.org/abs/2606.26440 (version 1), Section 1.1.1: "We conjecture that Theorem 1.6
is sharp, in the sense that the exponent 1/2 + 1/p^k in the exponent of q is the best possible",
stated there as Conjecture 1.7 (the assertion on function fields).

**What was wrong.** The display in Conjecture 1.7, an equality with an error o(1) in the exponent,
was taken for every large n. This is false for a reason that is not meant: the substitution t ↦ ct
multiplies the sum over the primes of degree n by χ(c)^(-n(n-1)), so the sum is 0 if the order of χ
does not divide n(n-1). The source has the same remark for the homology, after Theorem 1.6.

**What changed.** The conjecture is stated in the sense that the source gives to it: the exponent
cannot be improved. For every δ > 0 there are infinitely many degrees n for which the sum is at
least q^((1/2 + 1/ℓ^k - δ) n). The upper bound with the exponent 1/2 + 1/ℓ^k is Theorem 1.6.

Notes.
* The prime p of Conjecture 1.7 is ℓ here, and p is the characteristic of the field F with q
  elements. As in the source, q is odd, and the order of χ is ℓ^k, or 2 ℓ^k if ℓ is odd.
* The sum is over the monic irreducible polynomials π of degree n, and G_χ(π) is the sum over the
  residues a modulo π of (a/π)_χ ψ(res(a/π)). If π is monic of degree n and a has degree less than
  n, then the coefficient of t^(-1) in a/π is the coefficient of t^(n-1) in a.
* The power residue symbol (a/π)_χ is χ of the norm of a from F[t]/π to F.
* The order 2 (ℓ = 2 and k = 1) is known: the exponent is 1.
* A program gave sums in agreement with the exponent: about q^(5n/6)/n for the order 3 (q = 7, 13,
  19) and q^(3n/4)/n for the order 4 (q = 5, 13, 17, 29), for small n with n(n-1) divisible by the
  order, and 0 for the other n.
* The conjecture of the source for number fields is not stated here.
-/

open Polynomial Filter

namespace OMA.S_arxiv_2606_26440_c2

variable {F : Type} [Field F] [Fintype F]

/-- The polynomial of degree less than n with the given coefficients. -/
noncomputable def poly (n : ℕ) (a : Fin n → F) : F[X] :=
  ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- The monic polynomial of degree n with the given lower coefficients. -/
noncomputable def monicPoly (n : ℕ) (v : Fin n → F) : F[X] :=
  X ^ n + poly n v

/-- The additive character x ↦ exp(2πi Tr(x)/p), with the trace from F to the prime field. -/
noncomputable def psi (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (x : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F x).val : ℂ) / p)

/-- The Gauss sum G_χ(π) for the monic polynomial π of degree n with lower coefficients v. -/
noncomputable def gauss (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (χ : MulChar F ℂ)
    (n : ℕ) (v : Fin n → F) : ℂ := by
  classical
  exact ∑ a : Fin n → F,
    χ (Algebra.norm F (AdjoinRoot.mk (monicPoly n v) (poly n a))) *
      psi p ((poly n a).coeff (n - 1))

/-- The sum of G_χ(π) over the monic irreducible polynomials π of degree n. -/
noncomputable def primeSum (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (χ : MulChar F ℂ)
    (n : ℕ) : ℂ := by
  classical
  exact ∑ v : Fin n → F, if Irreducible (monicPoly n v) then gauss p χ n v else 0

/-- The exponent 1/2 + 1/ℓ^k of Theorem 1.6 of the source is best possible. -/
theorem main : ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F],
    Odd p → ∀ (χ : MulChar F ℂ) (ℓ k : ℕ), ℓ.Prime → 0 < k →
    (orderOf χ = ℓ ^ k ∨ Odd ℓ ∧ orderOf χ = 2 * ℓ ^ k) →
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      (Fintype.card F : ℝ) ^ ((1 / 2 + 1 / (ℓ : ℝ) ^ k - δ) * (n : ℝ)) ≤
        ‖primeSum p χ n‖ / (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  sorry

end OMA.S_arxiv_2606_26440_c2
