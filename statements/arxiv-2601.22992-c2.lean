-- corrects: arxiv-2601.22992
import Mathlib

/-!
# Ehrhart quasi-polynomials of rational segments, https://arxiv.org/abs/2601.22992
Credit: @pankajarm

Partial answer, dimension one only: for a rational segment `P = [a, b]` (`a ≤ b`), the number of
integer points of `kP` is `⌊k b⌋ - ⌈k a⌉ + 1`, and `L_P(k) - (b - a) k` is periodic with period
`q` whenever `q a` and `q b` are integers; so `L_P` is a degree-one quasi-polynomial with leading
coefficient `b - a` and a `q`-periodic constant term (Ehrhart's theorem in dimension one). Which
quasi-polynomials occur in higher dimensions, the question of the source (the problem recalled by
the authors of arXiv:2601.22992), is not covered.
-/

namespace OMA.S_arxiv_2601_22992_c2

/-- Number of integer points of the `k`-th dilate of the segment `[a, b]`. -/
noncomputable def ehr (a b : ℚ) (k : ℕ) : ℕ :=
  {z : ℤ | (k : ℚ) * a ≤ z ∧ (z : ℚ) ≤ k * b}.ncard

theorem main : ∀ a b : ℚ, a ≤ b →
    (∀ k : ℕ, (ehr a b k : ℤ) = ⌊(k : ℚ) * b⌋ - ⌈(k : ℚ) * a⌉ + 1) ∧
    ∀ q : ℕ, 0 < q → (∃ m : ℤ, (q : ℚ) * a = m) → (∃ m : ℤ, (q : ℚ) * b = m) →
      Function.Periodic (fun k : ℕ => (ehr a b k : ℚ) - (b - a) * k) q := by
  sorry

end OMA.S_arxiv_2601_22992_c2
