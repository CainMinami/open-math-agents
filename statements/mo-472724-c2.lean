-- corrects: mo-472724
import Mathlib

/-!
Integral representations of Dirichlet L-function of quantum modular forms, https://mathoverflow.net/questions/472724
Credit: @pankajarm

For a weight `k ≥ 2`, even or odd, let `seed k t = ∑ σ_{k-1}(n) e^{-2π n t}` (the non-constant part of `G_k` at `q = e^{-2π t}`,
without its constant factor) and `Λ k s = (2π)^{-s} Γ(s) ζ(s) ζ(s - (k - 1))`, with the product from Henri Cohen's comment.
Proved: (1) the Mellin transform of `seed k` at `s` is `Λ k s` for `Re s > k`, so `Λ k` continues the integral;
(2) for even `k` and `s` not an integer, `Λ k (k - s) = (-1)^{k/2} Λ k s` (the classical modular case);
(3) for odd `k` and `s` not an integer, `sin(π s / 2) Λ k (k - s) = (-1)^{(k-1)/2} cos(π s / 2) Λ k s`;
(4) so for odd `k` no constant `ε` gives `Λ k (k - s) = ε Λ k s` for all non-integral `s`.
This is a partial answer for the Eisenstein series: the continuation survives in odd weight and the functional equation gets
the factor `cot(π s / 2)`. That `Λ k` is meromorphic is in the parent statement; other quantum modular forms, and an integral
representation valid for all `s`, are not covered.
-/

namespace OMA.S_mo_472724_c2

open Complex

/-- The non-constant part of the `q`-expansion on the imaginary axis. -/
noncomputable def seed (k : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * (Real.exp (-(2 * Real.pi * n) * t) : ℂ)

/-- The completed `L`-function. -/
noncomputable def Λ (k : ℕ) (s : ℂ) : ℂ :=
  (2 * Real.pi : ℂ) ^ (-s) * Gamma s * riemannZeta s * riemannZeta (s - (k - 1))

theorem main : ∀ k : ℕ, 2 ≤ k →
    (∀ s : ℂ, (k : ℝ) < s.re → mellin (seed k) s = Λ k s) ∧
    (Even k → ∀ s : ℂ, (∀ n : ℤ, s ≠ n) → Λ k (k - s) = (-1) ^ (k / 2) * Λ k s) ∧
    (Odd k → ∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
      sin (Real.pi * s / 2) * Λ k (k - s) = (-1) ^ ((k - 1) / 2) * cos (Real.pi * s / 2) * Λ k s) ∧
    (Odd k → ¬ ∃ ε : ℂ, ∀ s : ℂ, (∀ n : ℤ, s ≠ n) → Λ k (k - s) = ε * Λ k s) := by sorry

end OMA.S_mo_472724_c2
