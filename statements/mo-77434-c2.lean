-- corrects: mo-77434
import Mathlib

/-!
Convergence speed of Jacobi eigenvalue algorithm for parallel ordering (Brent-Luk)?,
https://mathoverflow.net/questions/77434
Credit: @pankajarm
One stage of the parallel (Brent-Luk) ordering for a real symmetric `4 × 4` matrix `A`: rotate the planes `(1,2)` and
`(3,4)` at once, `A' = Qᵀ A Q` with `Q` block diagonal with rotations `(c, s)` and `(u, v)`. Proved: (1) such rotations
killing both pivots `A'₁₂` and `A'₃₄` always exist; (2) whenever they do, the off-diagonal energy `off(M) = ∑_{i ≠ j} M_ij²`
drops by exactly `2 (A₁₂² + A₃₄²)`; (3) hence one stage has no uniform rate: some `A` with `off A > 0` is left with
`off A' = off A`. Indices `1..4` here are `0..3` in Lean. Only the first stage is modelled; the stages `(2,3)(1,4)` and
`(1,3)(2,4)` are the same up to relabelling, which is not formalized (the setting follows the parent statement).
This is a partial answer: convergence and its speed over whole sweeps, the actual question, are not covered.
-/

namespace OMA.S_mo_77434_c2

open Matrix

/-- The block diagonal orthogonal matrix of one parallel stage on the planes `(1,2)` and `(3,4)`. -/
def Q (c s u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, -s, 0, 0; s, c, 0, 0; 0, 0, u, -v; 0, 0, v, u]

/-- The matrix after the stage. -/
def stage (A : Matrix (Fin 4) (Fin 4) ℝ) (c s u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Q c s u v)ᵀ * A * Q c s u v

/-- Off-diagonal energy: the sum of squares of the off-diagonal entries. -/
def off (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else M i j ^ 2

/-- Admissible rotation parameters for `A`: two rotations that zero the two pivots. -/
def Admissible (A : Matrix (Fin 4) (Fin 4) ℝ) (c s u v : ℝ) : Prop :=
  c ^ 2 + s ^ 2 = 1 ∧ u ^ 2 + v ^ 2 = 1 ∧ stage A c s u v 0 1 = 0 ∧ stage A c s u v 2 3 = 0

theorem main :
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm → ∃ c s u v : ℝ, Admissible A c s u v) ∧
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm → ∀ c s u v : ℝ, Admissible A c s u v →
      off (stage A c s u v) = off A - 2 * (A 0 1 ^ 2 + A 2 3 ^ 2)) ∧
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm ∧ 0 < off A ∧
      ∀ c s u v : ℝ, Admissible A c s u v → off (stage A c s u v) = off A) := by sorry

end OMA.S_mo_77434_c2
