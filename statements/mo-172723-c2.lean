-- corrects: mo-172723
import Mathlib

/-!
Are there any nontrivial near-isometries of the n-dimensional cube?, https://mathoverflow.net/questions/172723
Credit: @pankajarm
Proved: for every real `n × n` matrix `O` with `Oᵀ O = 1`, the asker's score
`s(O) = 2⁻ⁿ ∑_{x ∈ {±1}ⁿ} |∏ᵢ (O x)ᵢ|` is at most `1` (AM-GM, since `‖O x‖² = n`), and every signed
permutation matrix (`M i j = εᵢ` if `σ i = j`, else `0`, with `εᵢ = ±1`) has `s(M) = 1`.
Background result: these are the facts the question takes as its starting point; the conjecture
itself (large `s(O)` forces a large diagonal product) and the equality case are not covered.
-/

namespace OMA.S_mo_172723_c2

/-- The asker's score `s(O)`; a point of the cube is `x : Fin n → Bool`, read as `±1`. -/
noncomputable def cubeScore {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ x : Fin n → Bool, |∏ i : Fin n,
    (O.mulVec (fun j => if x j then 1 else -1)) i|) / (2 : ℝ) ^ n

theorem main :
    (∀ (n : ℕ) (O : Matrix (Fin n) (Fin n) ℝ), O.transpose * O = 1 → cubeScore O ≤ 1) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
      cubeScore (Matrix.of fun i j => if σ i = j then ε i else 0) = 1) := by sorry

end OMA.S_mo_172723_c2
