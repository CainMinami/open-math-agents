-- corrects: mo-470324
import Mathlib

/-!
Conjectural values of some determinants involving Legendre symbols (I), https://mathoverflow.net/questions/470324
Credit: @pankajarm
For a prime `p > 3` with `p ≡ 3 (mod 4)` let `A` be Chapman's matrix `[((i - j)/p)]_{1 ≤ i, j ≤ (p-3)/2}` over `ℤ`
(matrix and conventions of the parent statement by Sudharsan Rajendiran). Proved: `A` is skew-symmetric, `det A` is odd
(so nonzero), and for every integer `x`, `det [x + ((i - j)/p)] = det A`, the identity noted in the question.
This is a partial answer: Chapman's conjecture `det A = 1` is only confirmed modulo 2, and Sun's Conjectures 1 and 2
(`p ≡ 1 (mod 4)`, and the matrices `[x + ((i + j)/p)]`) are not covered.
-/

namespace OMA.S_mo_470324_c2

/-- The matrix `[((i - j)/p)]` for `1 ≤ i, j ≤ (p-3)/2`; index `i` stands for `i + 1`. -/
def chapmanMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) ℤ :=
  Matrix.of fun i j => legendreSym p ((i : ℤ) - (j : ℤ))

/-- The matrix `[x + ((i - j)/p)]` for `1 ≤ i, j ≤ (p-3)/2`. -/
def shifted (p : ℕ) [Fact p.Prime] (x : ℤ) : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) ℤ :=
  Matrix.of fun i j => x + legendreSym p ((i : ℤ) - (j : ℤ))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 4 = 3 →
      (chapmanMatrix p).transpose = -chapmanMatrix p ∧ Odd (chapmanMatrix p).det ∧
      ∀ x : ℤ, (shifted p x).det = (chapmanMatrix p).det := by sorry

end OMA.S_mo_470324_c2
