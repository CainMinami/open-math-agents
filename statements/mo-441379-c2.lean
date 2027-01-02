-- corrects: mo-441379
import Mathlib

/-!
Multidimensional van der Waerden, bounds for squares, https://mathoverflow.net/questions/441379
Credit: @pankajarm

`f r` is the least `N` such that every `r`-colouring of `{1,…,N}²` has a monochromatic square
`(x,y), (x+d,y), (x,y+d), (x+d,y+d)` with `d > 0` (a square with `d < 0` has the same four corners as one with `d > 0`).
Partial answer: for every `r ≥ 1` we prove that `f r` exists (the squares are forced exactly for `N ≥ f r`) and the
explicit lower bound `f r > 13 ^ ⌊log₂ r⌋`; also `f 1 = 2` and `f 2 ≥ 15`.
No explicit upper bound is proved, so the question whether the tower-type upper bound can be improved is left open here,
and the lower bound is not claimed to be the best known.
-/

namespace OMA.S_mo_441379_c2

/-- Every `r`-colouring of `{1,…,N}²` has a monochromatic axis-parallel square. (`C` is given on all of `ℕ × ℕ`, but only
its values on `{1,…,N}²` are used.) -/
def Forced (r N : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Fin r, ∃ x y d : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 0 < d ∧ x + d ≤ N ∧ y + d ≤ N ∧
    C x y = C (x + d) y ∧ C x y = C x (y + d) ∧ C x y = C (x + d) (y + d)

/-- The least `N` for which squares are forced (the set is shown to be nonempty in `main`). -/
noncomputable def f (r : ℕ) : ℕ := sInf {N | Forced r N}

theorem main : (∀ r : ℕ, 1 ≤ r → (∀ N : ℕ, Forced r N ↔ f r ≤ N) ∧ 13 ^ Nat.log 2 r < f r) ∧
    f 1 = 2 ∧ 15 ≤ f 2 := by sorry

end OMA.S_mo_441379_c2
