-- corrects: mo-415945
import Mathlib

/-!
Finite groups G such that every Galois extension of group G is totally real, https://mathoverflow.net/questions/415945
Credit: @pankajarm

The base field is `ℚ`; "`L` has group `G`" means that `L` is a Galois number field with `Gal(L/ℚ) ≃* G`. Proved, for a finite
group `G`:
(1) if `G` has odd order, every such `L` is totally real (the example of the question);
(2) if `G` has a central element of order 2 and is the group of some Galois number field, then it is also the group of a
totally complex one (the asker's twisting argument, which needs the central involution only, not that `G` is a 2-group);
(3) so the conjecture "every `L` with group `G` is totally real iff `G` has odd order" holds for every `G` that is
abelian or a 2-group and is the group of at least one Galois number field.
This is a partial answer: even-order groups without a central involution, and base fields other than `ℚ`, are not
covered, and the existence of an extension with group `G` is a hypothesis in (2) and (3).
-/

namespace OMA.S_mo_415945_c2

open NumberField

/-- `L` is a Galois number field whose Galois group over `ℚ` is isomorphic to `G`. -/
def HasGroup (G : Type) [Group G] (L : Type) [Field L] [NumberField L] : Prop :=
  IsGalois ℚ L ∧ Nonempty ((L ≃ₐ[ℚ] L) ≃* G)

/-- Every Galois number field with group `G` is totally real. -/
def AllReal (G : Type) [Group G] : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], HasGroup G L → IsTotallyReal L

/-- Some Galois number field has group `G`. -/
def Realized (G : Type) [Group G] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L), HasGroup G L

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (Odd (Nat.card G) → AllReal G) ∧
    ((∃ t ∈ Subgroup.center G, orderOf t = 2) → Realized G →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L), HasGroup G L ∧ IsTotallyComplex L) ∧
    (((∀ a b : G, a * b = b * a) ∨ IsPGroup 2 G) → Realized G → (AllReal G ↔ Odd (Nat.card G))) := by sorry

end OMA.S_mo_415945_c2
