-- corrects: mo-284929
import Mathlib

/-!
# The expansion of Schubert's bitangent count, with the factor `d + 3`

Source: https://mathoverflow.net/questions/284929, question body. The question quotes Schubert's
bound on the number of bitangents of a plane algebraic curve of degree `d` as
`(1/2) d (d-2) (d-3) (d+2) = (1/2) d⁴ - d³ - (9/2) d² + 9 d`
and adds that this number of real bitangents is attained by a quartic (Trott's quartic, with
28 bitangents). The right-hand side, and the value 28 at `d = 4`, belong to the classical count
`(1/2) d (d-2) (d-3) (d+3)`; the factor `d + 2` on the left is a misprint.

Credit: corrected statement: @TataSatyaPratheek.

What was corrected (review issue #294751, following #237492): in the previous edition
`mo-284929` the left-hand side had the printed factor `d + 2` (that edition is refuted at
`d = 4`: 24 against 28). The factor is now `d + 3`; the quantifier `d ≥ 2`, the computation in
`ℚ` (so `d - 2` and `d - 3` are not truncated) and the right-hand side are unchanged.

Not stated here: the bitangent bound itself, its attainment by Trott's quartic, and the
question (a better bound for connected, embedded, cusp-free open curves).
-/

namespace OMA.S_mo_284929_c2

/-- The displayed equality, with the factor `d + 3`, holds for every degree `d ≥ 2`. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      (1 / 2 : ℚ) * d * (d - 2) * (d - 3) * (d + 3) =
        (1 / 2 : ℚ) * d ^ 4 - d ^ 3 - (9 / 2 : ℚ) * d ^ 2 + 9 * d := by
  sorry

end OMA.S_mo_284929_c2
