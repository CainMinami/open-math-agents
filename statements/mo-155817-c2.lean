-- corrects: mo-155817
import Mathlib

/-!
MathOverflow 155817. Compare directed naive homotopies without choosing a model
structure. The two interval factors are the external simplices Δ¹⁰ and Δ⁰¹
(the unique map to [0] is suppressed). Their product is Δ¹¹.
-/
namespace OMA.S_mo_155817_c2
open CategoryTheory

abbrev D := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ
abbrev Bi := D ⥤ Type
abbrev I (p : SimplexCategoryᵒᵖ) := p.unop ⟶ SimplexCategory.mk 1
def v (i : Fin 2) (p : SimplexCategoryᵒᵖ) : I p :=
  SimplexCategory.const p.unop (.mk 1) i

def horizontal : Bi where
  obj X := I X.1
  map f := ↾fun t => f.1.unop ≫ t
  map_id _ := by apply ConcreteCategory.hom_ext; intro t; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro t; simp

def vertical : Bi where
  obj X := I X.2
  map f := ↾fun t => f.2.unop ≫ t
  map_id _ := by apply ConcreteCategory.hom_ext; intro t; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro t; simp

def prod (A J : Bi) : Bi where
  obj X := A.obj X × J.obj X
  map f := ↾fun x => (A.map f x.1, J.map f x.2)
  map_id _ := by apply ConcreteCategory.hom_ext; intro x; simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (A.map_comp_apply f g x.1) (J.map_comp_apply f g x.2)

abbrev square := prod horizontal vertical

def Homotopy (J : Bi) (e : Fin 2 → ∀ X, J.obj X) {A B : Bi} (F G : A ⟶ B) : Prop :=
  ∃ T : prod A J ⟶ B, (∀ X a, T.app X (a, e 0 X) = F.app X a) ∧
    (∀ X a, T.app X (a, e 1 X) = G.app X a)

abbrev H {A B : Bi} := @Homotopy horizontal (fun i X => v i X.1) A B
abbrev V {A B : Bi} := @Homotopy vertical (fun i X => v i X.2) A B
abbrev S {A B : Bi} := @Homotopy square (fun i X => (v i X.1, v i X.2)) A B

/-- The two intermediate maps correspond to corners (1,0) and (0,1). -/
def Both {A B : Bi} (F G : A ⟶ B) : Prop :=
  (∃ P, H F P ∧ V P G) ∧ (∃ Q, V F Q ∧ H Q G)

theorem main :
    (∀ (A B : Bi) (F G : A ⟶ B),
      ((H F G ∨ V F G) → S F G) ∧
      (S F G → Both F G) ∧
      (Relation.EqvGen S F G ↔ Relation.EqvGen (fun f g => H f g ∨ V f g) F G)) ∧
    (∃ (A B : Bi) (F G : A ⟶ B), Both F G ∧ ¬ S F G) := by sorry

end OMA.S_mo_155817_c2
