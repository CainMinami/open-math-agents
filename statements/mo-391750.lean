import Mathlib

/-!
# Recognizing the Gray comma condition by ordinary lifting data

Source: https://mathoverflow.net/questions/391750
Credit: @czm111111

We answer the specified Gray case. The result works uniformly for **any**
comparison J : E → D and projection q : D → B. For p : E → B use the
pseudocomma D = (B / p), its first projection q, and the identity-square
inclusion J. Thus d is a base arrow into p(e), a map f in D is a square
with invertible filler, and qJ = p. The criterion requires no choice of
lifts for maps *between* squares. It applies also to (2,1)-categories.

Use the universal-counit description of biadjunction. A pseudonatural
counit exhibits a right biadjoint exactly when postcomposition with that
counit induces equivalences on hom categories. In the pseudo-slice the
projected counit must be a pseudonatural equivalence, tested componentwise.
Indeed it supplies the comparison of the right adjoint with the base
projection. The comparison for the unit is then the projected triangle.
We require the right adjoint itself to be a strict 2-functor.

The test chooses a square k at each d with base an equivalence. Ask for
unique lifting of comparisons of factorizations. Only the identity at
each Jx needs to have a factorization up to isomorphism. Lift individual
squares between the d's, with invertible comparison to k, respecting
identities and pasting. Only the underlying ordinary category of D occurs
in this last step. All other factorizations and a strictly functorial
action on maps between squares follow.
-/

open CategoryTheory CategoryTheory.Bicategory
namespace OMA.S_mo_391750
universe u v w u' v' w' u'' v'' w''

variable {E : Type u} {D : Type u'} {B : Type u''}
  [Bicategory.{w,v} E] [Bicategory.{w',v'} D] [Bicategory.{w'',v''} B]
  [Strict E] [Strict D]

def OverEquiv (q : D ⥤ᵖ B) {x y : D} (k : x ⟶ y) : Prop :=
  ∃ l : q.obj y ⟶ q.obj x,
    Nonempty (q.map k ≫ l ≅ 𝟙 (q.obj x)) ∧ Nonempty (l ≫ q.map k ≅ 𝟙 (q.obj y))

def Cartesian (J : E ⥤ᵖ D) (q : D ⥤ᵖ B) {r : E} {d : D}
    (k : J.obj r ⟶ d) : Prop :=
  OverEquiv q k ∧
  (∀ (x : E) (h : J.obj x ⟶ d), ∃ g : x ⟶ r, Nonempty (J.map g ≫ k ≅ h)) ∧
  ∀ (x : E) (g h : x ⟶ r), Function.Bijective (fun a : g ⟶ h => J.map₂ a ▷ k)

def GrayRight (J : E ⥤ᵖ D) (q : D ⥤ᵖ B) : Prop :=
  ∃ (R : StrictPseudofunctor D E)
    (c : Pseudofunctor.StrongTrans (R.toPseudofunctor.comp J) (Pseudofunctor.id D)),
    ∀ d, Cartesian J q (r := R.obj d) (c.app d)

def compositor (J : E ⥤ᵖ D) (r : D ⥤ E) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
    J.map (r.map (f ≫ g)) ⟶ J.map (r.map f) ≫ J.map (r.map g) :=
  J.map₂ (eqToHom (r.map_comp f g)) ≫ (J.mapComp (r.map f) (r.map g)).hom

structure Ordinary (J : E ⥤ᵖ D) (q : D ⥤ᵖ B) where
  r : D ⥤ E
  k : ∀ d, J.obj (r.obj d) ⟶ d
  baseEquiv : ∀ d, OverEquiv q (k d)
  seed : ∀ x : E, ∃ u : x ⟶ r.obj (J.obj x),
    Nonempty (J.map u ≫ k (J.obj x) ≅ 𝟙 (J.obj x))
  compare : ∀ (d : D) (x : E) (g h : x ⟶ r.obj d),
    Function.Bijective (fun a : g ⟶ h => J.map₂ a ▷ k d)
  sq : ∀ {x y : D} (f : x ⟶ y), J.map (r.map f) ≫ k y ≅ k x ≫ f
  one : ∀ x, (sq (𝟙 x)).hom =
    (J.map₂ (eqToHom (r.map_id x)) ≫ (J.mapId (r.obj x)).hom) ▷ k x ≫
      (λ_ (k x)).hom ≫ (ρ_ (k x)).inv
  paste : ∀ {x y z : D} (f : x ⟶ y) (g : y ⟶ z), (sq (f ≫ g)).hom =
    compositor J r f g ▷ k z ≫ (α_ _ _ _).hom ≫ J.map (r.map f) ◁ (sq g).hom ≫
      (α_ _ _ _).inv ≫ (sq f).hom ▷ g ≫ (α_ _ _ _).hom

theorem main : ∀ {E : Type u} {D : Type u'} {B : Type u''}
    [Bicategory.{w,v} E] [Bicategory.{w',v'} D] [Bicategory.{w'',v''} B]
    [Strict E] [Strict D] (J : E ⥤ᵖ D) (q : D ⥤ᵖ B),
    GrayRight J q ↔ Nonempty (Ordinary J q) := by
  sorry

end OMA.S_mo_391750
