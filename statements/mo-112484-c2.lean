-- corrects: mo-112484
import Mathlib

/-!
Comparing ideal class numbers of different orders, https://mathoverflow.net/questions/112484
Credit: @pankajarm
In a comment the asker says the class number of `R = ℤ[X]/(P)` he means is the number of `GL₂(ℤ)`-similarity classes of
integer matrices with characteristic polynomial `P` (Latimer–MacDuffee–Taussky). For `P = X² + (4k + 3)`, `k ≥ 0`, it is
proved that `A = [[0, -(4k+3)], [1, 0]]` and `B = [[1, -2], [2k+2, -1]]` both have characteristic polynomial `P`, are
similar over `ℚ`, and are not similar over `ℤ` (as `B ≡ 1 mod 2`). So this class number of `ℤ[√-(4k+3)]` is at least 2;
for `k = 0` the maximal order `ℤ[(1+√-3)/2]` has class number 1 (a standard fact, not proved here).
This is a partial answer: it gives a family where the two numbers differ; no general comparison, no exact count and no
pari/gp method is given. The surjectivity asked about in the parent statement is not covered.
-/

namespace OMA.S_mo_112484_c2

open Polynomial

/-- The companion matrix of `X² + (4k + 3)`. -/
def matA (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -(4 * k + 3); 1, 0]

/-- A second integer matrix with characteristic polynomial `X² + (4k + 3)`. -/
def matB (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -2; 2 * k + 2, -1]

theorem main : ∀ k : ℤ, 0 ≤ k →
    (matA k).charpoly = X ^ 2 + C (4 * k + 3) ∧ (matB k).charpoly = X ^ 2 + C (4 * k + 3) ∧
    (∃ V : Matrix (Fin 2) (Fin 2) ℚ, V.det ≠ 0 ∧
      V * (matA k).map (Int.cast : ℤ → ℚ) = (matB k).map (Int.cast : ℤ → ℚ) * V) ∧
    ¬ ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ U * matA k = matB k * U := by sorry

end OMA.S_mo_112484_c2
