-- corrects: mo-376510
import Mathlib

/-!
About the elements of bounded order in finite groups, https://mathoverflow.net/questions/376510
Credit: @pankajarm
J_n is the set of ratios |{x ∈ G : x^n = 1}| / |G| over finite groups G. Proved for n = 2: if more
than 3/4 of the elements of G satisfy x² = 1 then all do, so J_2 has no element strictly between
3/4 and 1, and 3/4 ∈ J_2 (the dihedral group of order 8, as R. van Dobben de Bruyn notes). The gap
is C. T. C. Wall's (cited by verret). Immediate consequences, not stated separately: J_2 ≠ ℚ ∩ [0,1],
and for n = 2 the infinite product of the second question is 0. This is a partial answer: n ≠ 2 is
not covered.
-/

namespace OMA.S_mo_376510_c2

/-- The set `J_n` of ratios `|{x ∈ G : x ^ n = 1}| / |G|` over all finite groups `G`. -/
def J (n : ℕ) : Set ℚ :=
  {r | ∃ (G : Type) (_ : Group G) (_ : Finite G),
    r = (Nat.card {x : G // x ^ n = 1} : ℚ) / (Nat.card G : ℚ)}

theorem main :
    (∀ (G : Type) [Group G] [Finite G],
      3 * Nat.card G < 4 * Nat.card {x : G // x ^ 2 = 1} → ∀ x : G, x ^ 2 = 1) ∧
    (∀ r ∈ J 2, r ≤ 3 / 4 ∨ r = 1) ∧
    (3 / 4 : ℚ) ∈ J 2 := by
  sorry

end OMA.S_mo_376510_c2
