-- corrects: mo-312742
import Mathlib

/-!
# General rank-three character degrees for the minus-type orthogonal polar graph `O⁻(2m, 2)`

Source: https://mathoverflow.net/questions/312742
Credit: @Kay0k1, @yhay81

The parent statement `mo-312742` hardcoded the single dimension `2m = 16` (`m = 8`), reducing
the character-degree calculation to a finite `norm_num`/`omega` check on fixed constants
`66, 8127, 63, -129, 21844, 10794`.

This corrected edition states the general family for every `m ≥ 2` (the polar graph on
singular points of the minus-type orthogonal space of dimension `2m` over `𝔽₂`):
with vertex count `v = (2^(m-1) - 1) * (2^m + 1)`, valency `k = 2 * (2^(m-2) - 1) * (2^(m-1) + 1)`,
and quadratic eigenvalue equation `x^2 + (2^(m-2) + 2) * x = (2^(m-2) - 1) * (2^(m-1) + 1)`,
the two distinct integer eigenvalues `r > s` and their multiplicities `f, g` satisfying
`1 + f + g = v` and `k + r * f + s * g = 0` are uniquely forced to be:
- `r = 2^(m-2) - 1`,
- `s = -(2^(m-1) + 1)`,
- `3 * f = 4 * (2^(2*m - 2) - 1)`, and
- `3 * g = (2^(m-1) - 2) * (2^m + 1)`.
(For `m = 8` this recovers `r = 63, s = -129, f = 21844, g = 10794`.)

Not covered: constructing the orthogonal group `O⁻(2m, 2)` or its full character table.
-/

namespace OMA.S_mo_312742_c2

/-- For every `m ≥ 2`, the eigenvalues `r > s` and multiplicities `f, g` of the `O⁻(2m, 2)`
polar graph on singular points are uniquely determined by the strongly regular graph equations. -/
theorem main :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (r s f g : ℤ),
        r > s →
        r ^ 2 + ((2 : ℤ) ^ (m - 2) + 2) * r = ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) →
        s ^ 2 + ((2 : ℤ) ^ (m - 2) + 2) * s = ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) →
        1 + f + g = ((2 : ℤ) ^ (m - 1) - 1) * ((2 : ℤ) ^ m + 1) →
        2 * ((2 : ℤ) ^ (m - 2) - 1) * ((2 : ℤ) ^ (m - 1) + 1) + r * f + s * g = 0 →
        r = (2 : ℤ) ^ (m - 2) - 1 ∧
        s = -((2 : ℤ) ^ (m - 1) + 1) ∧
        3 * f = 4 * ((2 : ℤ) ^ (2 * m - 2) - 1) ∧
        3 * g = ((2 : ℤ) ^ (m - 1) - 2) * ((2 : ℤ) ^ m + 1) := by
  sorry

end OMA.S_mo_312742_c2
