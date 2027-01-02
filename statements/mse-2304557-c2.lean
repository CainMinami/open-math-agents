-- corrects: mse-2304557
import Mathlib

/-!
A matrix with eigenvalues equal to the golden ratio and the golden conjugate, https://math.stackexchange.com/questions/2304557

Question (Anthony): let A(n) be the n × n matrix with entry 1 at (i,j), 1 ≤ i, j ≤ n, if i + j is a perfect power and 0
otherwise. For which n are the golden ratio φ and its conjugate ψ = 1 - φ both roots of the characteristic
polynomial? The asker conjectures: only for n = 6, 8, 9.
This is a partial answer. `main` proves, for the real matrix A(n):
(1) for every n, φ is a root if and only if ψ is a root (the asker was certain of this but gave no proof);
(2) for every n, φ is a root if and only if A(n)^2 - A(n) - 1 has determinant 0 (the test used in Jair Taylor's answer);
(3) for every n ≤ 20, φ is a root if and only if n is 6, 8 or 9.
The conjecture for n > 20 stays open here; Jair Taylor reports a floating-point computer search up to 500 with no other n.
A perfect power is a number b^e with e ≥ 2. The parent statement treated n = 8 only.
Credit: @pankajarm
-/

namespace OMA.S_mse_2304557_c2

/-- `m = b ^ e` for some `e ≥ 2`. -/
def PerfectPower (m : ℕ) : Prop := ∃ b e : ℕ, 2 ≤ e ∧ b ^ e = m

open Classical in
/-- The matrix A(n); the index `i : Fin n` stands for the row number `i + 1`. -/
noncomputable def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if PerfectPower ((i.val + 1) + (j.val + 1)) then 1 else 0

theorem main :
    (∀ n : ℕ, (A n).charpoly.IsRoot Real.goldenRatio ↔ (A n).charpoly.IsRoot Real.goldenConj) ∧
    (∀ n : ℕ, (A n).charpoly.IsRoot Real.goldenRatio ↔ (A n ^ 2 - A n - 1).det = 0) ∧
    (∀ n : ℕ, n ≤ 20 →
      ((A n).charpoly.IsRoot Real.goldenRatio ↔ n = 6 ∨ n = 8 ∨ n = 9)) := by sorry

end OMA.S_mse_2304557_c2
