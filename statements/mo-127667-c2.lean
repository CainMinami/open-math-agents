-- corrects: mo-127667
import Mathlib

/-!
# Baker-Norine rank classification on general banana graphs B_m

Source: https://mathoverflow.net/questions/127667
Credit: @Kay0k1, @yhay81

The parent statement `mo-127667` only specialized to the single genus-4 (`m = 5`),
degree `d = 3`, rank `r = 1` banana graph (a 4-line `omega` check).

This corrected edition states the general Baker-Norine rank classification for all
banana graphs `B_m` (two vertices joined by `m` parallel edges, genus `g = m - 1`),
all degrees `d < m`, and all ranks `r ≤ d`:
1. `HasRank m d r a ↔ ∃ k : ℤ, (r : ℤ) ≤ a + m * k ∧ a + m * k ≤ (d : ℤ) - r`;
2. Clifford's bound on `B_m`: if `d < m` and `d < 2 * r`, no divisor of degree `d`
   has Baker-Norine rank at least `r`;
3. exact class count: when `2 * r ≤ d < m`, the number of residue classes
   `a ∈ Fin m` with `HasRank m d r a` is `d - 2 * r + 1`.

Not covered: lifting sections to smoothings of nodal curves.
-/

namespace OMA.S_mo_127667_c2

open scoped Classical

/-- A degree-`d` divisor `(a, d - a)` on the banana graph `B_m` has Baker-Norine rank
at least `r` if for every effective degree-`r` divisor `(p, r - p)` (`0 ≤ p ≤ r`),
`(a - p, d - a - (r - p))` is linearly equivalent to an effective divisor modulo
chip-firing `(m, -m)`. -/
def HasRank (m d r : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p ≤ r →
    ∃ k : ℤ, (p : ℤ) ≤ a + (m : ℤ) * k ∧ a + (m : ℤ) * k ≤ (d : ℤ) - ((r - p : ℕ) : ℤ)

theorem main :
    (∀ m d r : ℕ, r ≤ d → d < m → ∀ a : ℤ,
      HasRank m d r a ↔ ∃ k : ℤ, (r : ℤ) ≤ a + (m : ℤ) * k ∧ a + (m : ℤ) * k ≤ (d : ℤ) - r) ∧
    (∀ m d r : ℕ, d < m → d < 2 * r → ∀ a : ℤ, ¬ HasRank m d r a) ∧
    (∀ m d r : ℕ, 2 * r ≤ d → d < m →
      ((Finset.univ : Finset (Fin m)).filter fun a =>
        ∃ k : ℤ, (r : ℤ) ≤ (a.val : ℤ) + (m : ℤ) * k ∧
          (a.val : ℤ) + (m : ℤ) * k ≤ (d : ℤ) - r).card = d - 2 * r + 1) := by
  sorry

end OMA.S_mo_127667_c2
