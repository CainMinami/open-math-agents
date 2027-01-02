-- corrects: mo-235894
import Mathlib

/-!
Fast Fourier Transforms for non-trigonometric bases, https://mathoverflow.net/questions/235894
Credit: @pankajarm
Chebyshev case, as a verified procedure. For `N ≥ 1`, the nodes `x_j = cos(π(2j+1)/(2N))`, `j < N`, and
`p = ∑_{l<N} c_l T_l`, the coefficients are recovered exactly from the samples: for `k < N`,
`∑_j p(x_j) T_k(x_j) = w_k c_k` with `w_0 = N` and `w_k = N/2` for `k ≥ 1`. Since `T_k(x_j) = cos(kπ(2j+1)/(2N))`,
this sum is a discrete cosine transform of the samples, which is what makes the Chebyshev transform fast.
The formula is standard (discrete orthogonality of Chebyshev polynomials at the Chebyshev nodes).
This is a partial answer: it covers the Chebyshev basis only; Hermite, Legendre and Zernike bases and any operation
count are not covered. The parent statement gives the identity `T_k(cos θ) = cos(kθ)` used here.
-/

namespace OMA.S_mo_235894_c2

open Polynomial Polynomial.Chebyshev

/-- The Chebyshev nodes `cos(π(2j+1)/(2N))`. -/
noncomputable def cnode (N j : ℕ) : ℝ := Real.cos (Real.pi * (2 * j + 1) / (2 * N))

/-- The Chebyshev expansion `∑_{l<N} c_l T_l`. -/
noncomputable def expansion (N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ l ∈ Finset.range N, C (c l) * T ℝ (l : ℤ)

theorem main : ∀ (N : ℕ) (c : ℕ → ℝ) (k : ℕ), k < N →
    ∑ j ∈ Finset.range N, (expansion N c).eval (cnode N j) * (T ℝ (k : ℤ)).eval (cnode N j) =
      (if k = 0 then (N : ℝ) else (N : ℝ) / 2) * c k := by sorry

end OMA.S_mo_235894_c2
