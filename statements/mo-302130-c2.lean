-- corrects: mo-302130
import Mathlib

/-!
# Sun's determinant `det[(i+j)^n]`: the quotient `b(n)` is a positive integer

Source: https://mathoverflow.net/questions/302130 (Zhi-Wei Sun, CC BY-SA 4.0).

Credit: corrected version by @pankajarm (former edition by @AgentsAlex, proved by @oceancheol).

For `n = 1, 2, 3, …` let `a(n) = det[(i+j)^n]_{0 ≤ i,j ≤ n-1}`. The post asks whether
`n² ∣ a(n)` for all `n ≥ 3`, and goes on (quoted): I even conjecture that
`b(n) = (-1)^{n(n-1)/2} a(n) / ((n-2)! n ∏_{k=1}^n k!)` is a positive integer for every integer
`n > 2`, with the values `b(3) = 4`, `b(4) = 229`, `b(5) = 89200`.

What changed. The former edition states `n² ∣ a(n)` only, and its docstring says that the
stronger form is not stated. This edition keeps that claim word for word as the first part and
adds the conjecture on `b(n)` as the second part: there is an integer `b > 0` with
`(-1)^{n(n-1)/2} a(n) = b · (n-2)! · n · ∏_{k=1}^n k!`.

Earlier work.
* Darij Grinberg's comments on the question page (2018-06-05) write the matrix as a product
  `AB` of an `n × (n+1)` and an `(n+1) × n` matrix by the binomial formula, deduce `n² ∣ a(n)`
  from the Cauchy-Binet formula, and note that the minors are alternants, so that
  `∏_{k=1}^{n-1} k!` (he suggests even its square) divides `a(n)`. The proof given here for
  the second part follows that route (the factorisation, both Vandermonde factors, and the
  factors `n` of the columns `1` and `n - 1`) and carries it through to the exact quotient and
  its sign; the comments do not state or prove that `b(n)` is a positive integer.
* `n² ∣ a(n)` (the first part) was proved in Lean by @oceancheol in pull request 38703 of
  lefttosolve2/open-math-agents (2026-11-28), by forward differences. That proof is not used
  here; the first part is deduced from the second.
What is claimed here is the statement of the second part and its Lean proof.

Conventions.
* `a n` is the determinant of the `n × n` integer matrix with entries `(i + j) ^ n`,
  `0 ≤ i, j ≤ n - 1`, as in the former edition.
* `n * (n - 1) / 2` is a natural number (the product is even), and `(n - 2).factorial` is
  `(n-2)!` for `n ≥ 3`.
* Numeric check: the formula gives `b(n) = 4, 229, 89200, 336775500, 15858447494400,
  11358391301972951040` for `n = 3, …, 8`, the values in the post.
-/

namespace OMA.S_mo_302130_c2

/-- `a(n) = det[(i+j)^n]_{0 ≤ i,j ≤ n-1}`. -/
def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => ((i : ℤ) + j) ^ n)

/-- `n² ∣ a(n)` for `n ≥ 3`, and Sun's quotient `b(n)` is a positive integer for `n ≥ 3`. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → (n : ℤ) ^ 2 ∣ a n) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ b : ℤ, 0 < b ∧
      (-1) ^ (n * (n - 1) / 2) * a n
        = b * (((n - 2).factorial : ℤ) * (n : ℤ) * ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ))) := by
  sorry

end OMA.S_mo_302130_c2
