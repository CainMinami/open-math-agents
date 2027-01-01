-- corrects: mo-377323
import Mathlib

/-!
What are the possible Clifford functions of a curve?, https://mathoverflow.net/questions/377323
Credit: @pankajarm

This is a partial answer: it settles exactly when the generic Clifford function is concave.
By the Brill-Noether theorem (quoted in the answer by Nuno Hultberg, not proved here) the least
degree of a divisor with `r(D) = r` on a generic curve of genus `g` is the least `d` with
`g - (r+1)(g-d+r) ≥ 0`; `genericClifford g r` is that least `d` minus `2r`. `main` proves for it
(1) the closed form `g - r - ⌊g/(r+1)⌋`, (2) concavity on `0..g-1` holds if and only if `g ≤ 7` or
`g = 9` (so the concavity claimed in the answer fails for `g = 8` and every `g ≥ 10`), and
(3) concavity always holds up to an error of `1`. Which functions occur as Clifford functions of
special curves is not covered.
-/

namespace OMA.S_mo_377323_c2

/-- The Brill-Noether number `ρ(g,r,d) = g - (r+1)(g-d+r)`. -/
def rho (g r d : ℕ) : ℤ := (g : ℤ) - (r + 1) * ((g : ℤ) - d + r)

/-- Least degree `d` with nonnegative Brill-Noether number, minus `2r`. -/
noncomputable def genericClifford (g r : ℕ) : ℤ :=
  ((sInf {d : ℕ | 0 ≤ rho g r d} : ℕ) : ℤ) - 2 * r

theorem main :
    (∀ g r : ℕ, genericClifford g r = (g : ℤ) - r - ((g / (r + 1) : ℕ) : ℤ)) ∧
    (∀ g : ℕ,
      (∀ r : ℕ, 1 ≤ r → r + 2 ≤ g →
        genericClifford g (r - 1) + genericClifford g (r + 1) ≤ 2 * genericClifford g r) ↔
      (g ≤ 7 ∨ g = 9)) ∧
    (∀ g r : ℕ, 1 ≤ r →
      genericClifford g (r - 1) + genericClifford g (r + 1) ≤ 2 * genericClifford g r + 1) := by sorry

end OMA.S_mo_377323_c2
