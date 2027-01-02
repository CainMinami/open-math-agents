-- corrects: arxiv-2306.09842
import Mathlib

/-!
# Multiplicativity of the twisted power divisor sums of Eisenstein series

Source: https://arxiv.org/abs/2306.09842 (Dan Fretwell and Jenny Roberts, "Newform Eisenstein
congruences of local origin"), Section 3.1.
Credit: @pankajarm

This is a background result; the conjecture of the paper on Eisenstein congruences of local origin
is not covered. For completely multiplicative ψ, φ (monoid homomorphisms ℕ →* R into a commutative
ring, which contains Dirichlet characters extended by zero), the divisor sum
σ(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^(k-1), the n-th Fourier coefficient of the Eisenstein series
E_k^{ψ,φ} used in the paper, satisfies σ(mn) = σ(m) σ(n) for coprime m, n, and σ(1) = 1. With
the Hecke relation at primes (identity (4) of the paper) this is the classical fact that
E_k^{ψ,φ} is a normalised Hecke eigenform.
-/

namespace OMA.S_arxiv_2306_09842_c2

/-- The generalised power divisor sum σ_{k-1}^{ψ,φ}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^(k-1). -/
noncomputable def sigma {R : Type} [CommRing R] (ψ φ : ℕ →* R) (k n : ℕ) : R :=
  ∑ d ∈ n.divisors, ψ (n / d) * φ d * (d : R) ^ (k - 1)

theorem main : ∀ {R : Type} [CommRing R] (ψ φ : ℕ →* R) (k : ℕ),
    sigma ψ φ k 1 = 1 ∧
      ∀ m n : ℕ, Nat.Coprime m n → sigma ψ φ k (m * n) = sigma ψ φ k m * sigma ψ φ k n := by
  sorry

end OMA.S_arxiv_2306_09842_c2
