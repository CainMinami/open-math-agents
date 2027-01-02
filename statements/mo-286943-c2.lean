-- corrects: mo-286943
import Mathlib

/-!
Does there exist an algorithm that decomposes a matrix into a minimal number of elementary matrices
for F₂?, https://mathoverflow.net/questions/286943
Credit: @pankajarm
`main` proves that the CNOT gates generate exactly the invertible linear maps of `F₂ⁿ`: the matrix
`cnot i j = 1 + E_{j,i}` acts as `C_{i,j}` (it replaces `x_j` by `x_j ⊕ x_i`), and a matrix over
`ZMod 2` is a finite product of such gates (`i ≠ j`) if and only if its determinant is nonzero.
Background result: this is the existence of a decomposition (Gaussian elimination, via Mathlib's
transvection normal form); the question of an efficient algorithm minimising `r` is not covered.
-/

namespace OMA.S_mo_286943_c2

open Matrix

/-- The matrix of the question's `C_{i,j}` on column vectors: `x_j ↦ x_i ⊕ x_j`. -/
def cnot {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.single j i 1

theorem main :
    ∀ n : ℕ,
      (∀ (i j : Fin n) (x : Fin n → ZMod 2), i ≠ j →
        (cnot i j).mulVec x = Function.update x j (x j + x i)) ∧
      ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
        M.det ≠ 0 ↔
          ∃ l : List (Fin n × Fin n), (∀ p ∈ l, p.1 ≠ p.2) ∧
            M = (l.map fun p => cnot p.1 p.2).prod := by sorry

end OMA.S_mo_286943_c2
