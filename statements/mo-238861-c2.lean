-- corrects: mo-238861
import Mathlib

/-!
Spectrum of Kernel - Discrete orthogonal polynomials, https://mathoverflow.net/questions/238861
Credit: @pankajarm
Two facts behind the question about Christoffel-Darboux kernels, over the reals.
(1) The Christoffel-Darboux identity: if p_0, p_1, ... satisfy a three-term recurrence
x p_j = a_(j+1) p_(j+1) + b_j p_j + a_j p_(j-1) (with p_(-1) = 0), then
(x - y) * sum_(j ≤ k) p_j(x) p_j(y) = a_(k+1) (p_(k+1)(x) p_k(y) - p_k(x) p_(k+1)(y)).
(2) If f_0, ..., f_(k-1) are orthonormal on N points for weights w ≥ 0, the kernel
K(m, n) = √(w m) √(w n) sum_j f_j(m) f_j(n) is symmetric, satisfies K^2 = K, has trace k, and each eigenvalue is 0 or 1.
So a kernel of this Christoffel-Darboux form is an orthogonal projection, with spectrum in {0, 1}.
Background result: the question's gamma-function kernel, its limit k → ∞, and the Meixner identification are not covered.
-/

namespace OMA.S_mo_238861_c2

open Matrix

/-- The weighted Christoffel-Darboux kernel of `f₀, …, f_{k-1}` on `N` points. -/
noncomputable def cdKernel {N k : ℕ} (w : Fin N → ℝ) (f : Fin k → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n => √(w m) * √(w n) * ∑ j, f j m * f j n

theorem main :
    (∀ (p : ℕ → ℝ → ℝ) (a b : ℕ → ℝ),
      (∀ x, x * p 0 x = a 1 * p 1 x + b 0 * p 0 x) →
      (∀ j x, x * p (j + 1) x = a (j + 2) * p (j + 2) x + b (j + 1) * p (j + 1) x + a (j + 1) * p j x) →
      ∀ k x y, (x - y) * ∑ j ∈ Finset.range (k + 1), p j x * p j y =
        a (k + 1) * (p (k + 1) x * p k y - p k x * p (k + 1) y)) ∧
    (∀ (N k : ℕ) (w : Fin N → ℝ) (f : Fin k → Fin N → ℝ), (∀ m, 0 ≤ w m) →
      (∀ i j, ∑ m, w m * f i m * f j m = if i = j then 1 else 0) →
      (cdKernel w f)ᵀ = cdKernel w f ∧ cdKernel w f * cdKernel w f = cdKernel w f ∧
      (cdKernel w f).trace = k ∧
      ∀ (v : Fin N → ℝ) (c : ℝ), v ≠ 0 → cdKernel w f *ᵥ v = c • v → c = 0 ∨ c = 1) := by sorry

end OMA.S_mo_238861_c2
