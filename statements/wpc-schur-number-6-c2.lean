-- corrects: wpc-schur-number-6
import Mathlib

/-!
The Schur number S(6), https://en.wikipedia.org/wiki/Schur%27s_theorem
Credit: @pankajarm

Background result, not the value of `S(6)`, which stays open. Proved here: Schur's tripling
construction. If `{1, ..., n}` has a colouring with `k` colours and no monochromatic `x + y = z`
(`x = y` allowed), then `{1, ..., 3n + 1}` has one with `k + 1` colours (new colour on `n + 1, ..., 2n + 1`,
old colours repeated on `2n + 2, ..., 3n + 1`). Also: having a monochromatic sum is inherited by longer
ranges, and hence every `S` that forces a monochromatic sum for 6 colours exceeds `3n + 1` whenever
`{1, ..., n}` is 5-colourable sum-free; in the usual convention `S(6) ≥ 3 S(5) + 1`. With `S(5) = 160`
this gives 481, below the known 537; it is not a new bound. Definitions follow @mwhuss's statement.
-/

namespace OMA.S_wpc_schur_number_6_c2

/-- A colouring of `{1, ..., S}` (as `Fin S`, the integer being `val + 1`) has a monochromatic
solution of `x + y = z`. -/
def HasMonochromaticSum (c S : ℕ) (color : Fin S → Fin c) : Prop :=
  ∃ x y z : Fin S, color x = color y ∧ color y = color z ∧ x.val + y.val + 1 = z.val

/-- Every colouring of `{1, ..., S}` with `c` colours has a monochromatic solution of `x + y = z`. -/
def IsSchur (c S : ℕ) : Prop :=
  ∀ color : Fin S → Fin c, HasMonochromaticSum c S color

theorem main :
    (∀ k n : ℕ, ¬ IsSchur k n → ¬ IsSchur (k + 1) (3 * n + 1)) ∧
    (∀ c S S' : ℕ, IsSchur c S → S ≤ S' → IsSchur c S') ∧
    (∀ n S : ℕ, ¬ IsSchur 5 n → IsSchur 6 S → 3 * n + 2 ≤ S) := by
  sorry

end OMA.S_wpc_schur_number_6_c2
