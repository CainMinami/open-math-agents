-- corrects: mo-270683
import Mathlib

/-!
Li-Yau inequality `4πk/|D| < λ_k < 4πk/|D| + c√k`, https://mathoverflow.net/questions/270683
Credit: @pankajarm
`main` proves both inequalities of the question, for every `k ≥ 1`, when `D` is a rectangle `(0,a) × (0,b)`, with a
constant `c` depending only on `a, b`. The eigenvalues are `π²(m²/a² + n²/b²)`, `m, n ≥ 1`; `lam a b k` is the `k`-th
smallest of them counted with multiplicity. `main` also checks that `sin(mπx/a) sin(nπy/b)` is a Dirichlet
eigenfunction with this eigenvalue, and that each `lam a b k` is one of the listed values.
This is a partial answer: the lower bound is Pólya's classical result for the case of rectangles, proved by counting
lattice points under a quarter ellipse. General planar domains are not covered, and the completeness of the system of
product eigenfunctions is used in the definition of `lam`, not proved.
-/

open Real

namespace OMA.S_mo_270683_c2

/-- The Dirichlet eigenvalue of the rectangle `(0,a) × (0,b)` with indices `m, n`. -/
noncomputable def eig (a b : ℝ) (m n : ℕ) : ℝ := π ^ 2 * ((m / a) ^ 2 + (n / b) ^ 2)

/-- The product eigenfunction with indices `m, n`. -/
noncomputable def eigenfun (a b : ℝ) (m n : ℕ) (x y : ℝ) : ℝ := sin (m * π * x / a) * sin (n * π * y / b)

/-- The number of index pairs `m, n ≥ 1` with eigenvalue at most `x`. -/
noncomputable def count (a b x : ℝ) : ℕ := {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ x}.ncard

/-- The `k`-th smallest eigenvalue, counted with multiplicity: the least `x` with at least `k` index pairs of
eigenvalue at most `x`. -/
noncomputable def lam (a b : ℝ) (k : ℕ) : ℝ := sInf {x : ℝ | k ≤ count a b x}

theorem main : ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ m n : ℕ,
      (∀ y, eigenfun a b m n 0 y = 0 ∧ eigenfun a b m n a y = 0) ∧
      (∀ x, eigenfun a b m n x 0 = 0 ∧ eigenfun a b m n x b = 0) ∧
      ∀ x y, -(deriv (deriv fun s => eigenfun a b m n s y) x + deriv (deriv fun s => eigenfun a b m n x s) y) =
        eig a b m n * eigenfun a b m n x y) ∧
    (∀ k, 1 ≤ k → ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ lam a b k = eig a b m n) ∧
    ∃ c : ℝ, ∀ k : ℕ, 1 ≤ k →
      4 * π / (a * b) * k < lam a b k ∧ lam a b k < 4 * π / (a * b) * k + c * √k := by sorry

end OMA.S_mo_270683_c2
