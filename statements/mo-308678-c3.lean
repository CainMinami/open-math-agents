-- corrects: mo-308678-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/308678/normalizers-of-abelian-sylows-in-simple-groups

The lower bound from `mo-308678-c2` is sharp. Over the field with eight elements,
`SL(2,8) = PSL(2,8)` has a Sylow subgroup of order seven whose normalizer has
order fourteen. The normalizer has no subgroup of order twenty-one, so it
cannot contain the semidirect product of the additive group of the field with
seven elements by its nonzero squares acting by multiplication. This settles
the proposed containment and shows why no larger uniform factor is possible.
-/

namespace OMA.S_mo_308678_c3

open Subgroup

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev ExampleGroup := Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 3)

/-- The subgroup of units that are squares. -/
def squareUnits (p : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range

/-- The square units act by multiplication on the additive group of `ZMod p`. -/
def squareAction (p : ℕ) : squareUnits p →* MulAut (Multiplicative (ZMod p)) :=
  (MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp
    ((AddAut.mulLeft : (ZMod p)ˣ →* Multiplicative (AddAut (ZMod p))).comp
      (squareUnits p).subtype)

abbrev SquareSemidirect (p : ℕ) := SemidirectProduct (Multiplicative (ZMod p)) (squareUnits p)
  (squareAction p)

theorem main :
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G →
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), 1 < Nat.card P →
        IsMulCommutative P → 2 * Nat.card P ≤ Nat.card (normalizer (P : Set G))) ∧
    (Finite ExampleGroup ∧ IsSimpleGroup ExampleGroup ∧ ¬ IsMulCommutative ExampleGroup ∧
      ∃ P : Sylow 7 ExampleGroup, Nat.card P = 7 ∧
        Nat.card (normalizer (P : Set ExampleGroup)) = 14 ∧
        ¬ ∃ f : SquareSemidirect 7 →* normalizer (P : Set ExampleGroup),
          Function.Injective f) := by
  sorry

end OMA.S_mo_308678_c3
