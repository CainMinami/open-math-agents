-- corrects: mo-176179
import Mathlib

/-!
MathOverflow 176179, representable functions on FinGrp.
The criterion uses tables in finite groups only. Each omitted row must be
separated from all selected rows in all tables by a single group word.
The column set is fixed independently of the function. This is an infinitary
characterization, with no assumption of finite generation or decidability.
-/
namespace OMA.S_mo_176179_c2

abbrev FinGrpFun : Type 1 := ∀ (G : Type) [Group G] [Finite G], ℕ

def IsRepresentable (f : FinGrpFun) : Prop :=
  ∃ (K : Type) (_ : Group K), ∀ (G : Type) [Group G] [Finite G],
    Finite (K →* G) ∧ f G = Nat.card (K →* G)

def IsSemirepresentable (f : FinGrpFun) : Prop :=
  ∃ a b : FinGrpFun, IsRepresentable a ∧ IsRepresentable b ∧
    ∀ (G : Type) [Group G] [Finite G], f G * b G = a G

/-- A column can record one value for each numbered map to each finite group table. -/
abbrev Column := ∀ n : ℕ, Group (Fin n) → ℕ → ℕ

def WordCriterion (f : FinGrpFun) : Prop :=
  ∃ rows : ∀ (G : Type) [Group G] [Finite G], Set (Column → G),
    (∀ (G : Type) [Group G] [Finite G],
      Finite (rows G) ∧ f G = Nat.card (rows G)) ∧
    ∀ (G : Type) [Group G] [Finite G] (x : Column → G), x ∉ rows G →
      ∃ w : FreeGroup Column, FreeGroup.lift x w ≠ 1 ∧
        ∀ (H : Type) [Group H] [Finite H] (y : Column → H), y ∈ rows H →
          FreeGroup.lift y w = 1

/-- The equivalences even apply to arbitrary input tables, since either side
forces invariance under isomorphisms. The multiplier in the second test
has positive values, as every word vanishes on the constant identity row. -/
theorem main :
    ∀ f : FinGrpFun,
      (IsRepresentable f ↔ WordCriterion f) ∧
      (IsSemirepresentable f ↔ ∃ b : FinGrpFun, WordCriterion b ∧
        WordCriterion (fun G _ _ => f G * b G)) := by sorry

end OMA.S_mo_176179_c2
