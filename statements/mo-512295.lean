import Mathlib

/-!
# Discrete condensed objects

Source: https://mathoverflow.net/questions/512295 (CC BY-SA 4.0).
Credit: @czm111111

Is the left adjoint to evaluation at the point on hypercomplete sheaves of a
presentable infinity-category fully faithful? What is its essential image?

Use the homotopy-category presentation of the problem. C and P are the homotopy
categories of the coefficients and of *all* coefficient-valued presheaves.
Work uniformly in the following standard presheaf operations, before any descent.

* E is restriction to the point. Its right adjoint R is right Kan extension
  from that full one-object subcategory, i.e. X ↦ (S ↦ X^(S.points)). Its
  counit is invertible by evaluation at the singleton. No adjunction on
  hypersheaves other than the one in the question is part of the input.
* K c and T c tensor spaces and presheaves of spaces with c. The input laws
  say the space tensor inverts trivial fibrations and the presheaf tensor
  is computed pointwise at the singleton.
* Model hyperdescent by locality for local acyclic fibrations of simplicial
  presheaves (the boundary-lifting description of hypercovers, as in Dugger,
  Hollander and Isaksen, *Hypercovers and simplicial presheaves*, §§3-6).
  A local lift is required over a finite jointly surjective cover.
  Locality is tested on hom sets after tensoring with **every** coefficient.
  This detects equivalences of the corresponding objects of C by Yoneda,
  since maps out of these tensors compute maps into the weighted limits.

This formulation quantifies over all realizations of these presheaf operations.
For an infinity-adjunction, invertibility of the unit can be checked in the
homotopy category and is equivalent to full faithfulness on mapping spaces.
Essential image likewise only involves objects and equivalences. The image
test uses only maps of hypersheaves that are equivalences at the point.
-/

namespace OMA.S_mo_512295

open CategoryTheory Opposite

universe u

abbrev SP := LightProfinite.{u}ᵒᵖ ⥤ SSet.{u}

abbrev pt := LightProfinite.of PUnit.{u+1}

abbrev atPt : SP.{u} ⥤ SSet.{u} := (evaluation _ _).obj (op pt)

/-- Local boundary lifting, with the cover allowed to depend on the square. -/
def LocalAcyclic {X Y : SP.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (S : LightProfinite.{u}), ∀ {A B : SSet.{u}} (i : A ⟶ B),
    SSet.modelCategoryQuillen.I i →
    ∀ (a : A ⟶ X.obj (op S)) (b : B ⟶ Y.obj (op S)),
      a ≫ p.app (op S) = i ≫ b →
      ∃ (m : ℕ) (U : Fin m → LightProfinite.{u}) (q : ∀ j, U j ⟶ S),
        (∀ s : S, ∃ j, ∃ t : U j, q j t = s) ∧
        ∀ j, ∃ l : B ⟶ X.obj (op (U j)),
          i ≫ l = a ≫ X.map (q j).op ∧ l ≫ p.app (op (U j)) = b ≫ Y.map (q j).op

variable {C P : Type*} [Category* C] [Category* P]

def Hyper (T : C → SP.{u} ⥤ P) : ObjectProperty P :=
  fun F => ∀ {X Y : SP.{u}} (p : X ⟶ Y), LocalAcyclic p → ∀ c : C,
    Function.Bijective (fun f : (T c).obj Y ⟶ F => (T c).map p ≫ f)

def PointOrthogonal {D : Type*} [Category* D] (U : D ⥤ C) (F : D) : Prop :=
  ∀ {A B : D} (f : A ⟶ B), IsIso (U.map f) →
    Function.Bijective (fun g : F ⟶ A => g ≫ f)

theorem main :
    ∀ (E : P ⥤ C) (R : C ⥤ P) (e : E ⊣ R), IsIso e.counit →
    ∀ (K : C → SSet.{u} ⥤ C) (T : C → SP.{u} ⥤ P),
    (∀ (c : C) {X Y : SSet.{u}} (p : X ⟶ Y),
      SSet.modelCategoryQuillen.I.rlp p → IsIso ((K c).map p)) →
    (∀ c, Nonempty (T c ⋙ E ≅ atPt ⋙ K c)) →
    ∀ (L : C ⥤ (Hyper T).FullSubcategory) (adj : L ⊣ (Hyper T).ι ⋙ E),
      IsIso adj.unit ∧
      ∀ F, L.essImage F ↔ PointOrthogonal ((Hyper T).ι ⋙ E) F := by
  sorry

end OMA.S_mo_512295
