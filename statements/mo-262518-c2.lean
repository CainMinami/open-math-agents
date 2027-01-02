-- corrects: mo-262518
import Mathlib

/-!
# Rank-deficient matrix polynomial for symmetric 2 × 2 matrices

Source: https://mathoverflow.net/questions/262518
Credit: @yhay81

The parent statement `mo-262518` refuted the unedited non-symmetric version of the claim in 13
lines (`A = I`, `B = I + E₁₁`, `C = I + E₁₂`), noting that the asker's edit restricts to
symmetric matrices. This statement states the symmetric-matrix version: if `A, B, C` are real
symmetric `2 × 2` matrices and `det M(x) = 0` for all `x` in a neighbourhood of `0`, where
`M(x)` has columns `(A x, 1)`, `(B x, 1)`, `(C x, 1)`, then `{A, B, C}` is linearly dependent.

Not covered: the higher-dimensional `n × n` generalization for `n ≥ 3`.
-/

namespace OMA.S_mo_262518_c2

/-- The `3 × 3` matrix with columns `(A x, 1)`, `(B x, 1)`, `(C x, 1)`. -/
def M (A B C : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(A.mulVec x) 0, (B.mulVec x) 0, (C.mulVec x) 0;
     (A.mulVec x) 1, (B.mulVec x) 1, (C.mulVec x) 1;
     1, 1, 1]

/-- For symmetric `2 × 2` real matrices `A, B, C`, if `det M(x) = 0` in a neighbourhood of `0`,
then `{A, B, C}` is linearly dependent. -/
theorem main :
    ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm → B.IsSymm → C.IsSymm →
      (∃ ε > 0, ∀ x : Fin 2 → ℝ, |x 0| < ε → |x 1| < ε → (M A B C x).det = 0) →
      ¬ LinearIndependent ℝ ![A, B, C] := by
  sorry

end OMA.S_mo_262518_c2
