-- corrects: mo-67586
import Mathlib

/-!
# Faithfulness of the characteristic-three transvection representation of G₄

Source: https://mathoverflow.net/questions/67586
Credit: @yhay81

The parent statement `mo-67586` only checked nine matrix identities on the two transvections
`A = !![1, 1; 0, 1]` and `B = !![1, 0; -1, 1]` in `Matrix (Fin 2) (Fin 2) (ZMod 3)`, without
identifying the subgroup they generate or proving faithfulness (as its own comment noted).

This corrected edition states that the two transvections `A, B ∈ SL(2, ZMod 3)` satisfy the
`G₄` presentation relations (`A^3 = 1`, `B^3 = 1`, `A*B*A = B*A*B`, `(A*B)^3 = -1 ≠ 1`),
generate the entire group `SL(2, ZMod 3)` (`Subgroup.closure {A, B} = ⊤`), and that
`SL(2, ZMod 3)` has exact order `24` (matching `|G₄| = 24`, hence the representation of `G₄`
modulo `3` is faithful).

Not covered: the general behavior of complex reflection groups modulo primes or other
Shephard–Todd groups beyond `G₄` at `p = 3`.
-/

namespace OMA.S_mo_67586_c2

/-- The first transvection `!![1, 1; 0, 1]` in `SL(2, ZMod 3)`. -/
def A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- The second transvection `!![1, 0; -1, 1]` in `SL(2, ZMod 3)`. -/
def B : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨!![1, 0; -1, 1], by decide⟩

/-- `A` and `B` satisfy the `G₄` presentation relations, generate all of `SL(2, ZMod 3)`,
and `|SL(2, ZMod 3)| = 24`. -/
theorem main :
    A ≠ 1 ∧ B ≠ 1 ∧
    A ^ 3 = 1 ∧ B ^ 3 = 1 ∧ A * B * A = B * A * B ∧ (A * B) ^ 3 = -1 ∧ (A * B) ^ 3 ≠ 1 ∧
    Subgroup.closure ({A, B} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ ∧
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  sorry

end OMA.S_mo_67586_c2
