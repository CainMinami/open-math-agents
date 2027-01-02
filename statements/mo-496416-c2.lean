-- corrects: mo-496416
import Mathlib

/-!
Slice of derived categories, https://mathoverflow.net/questions/496416
Credit: @Harry-Jing

The source. X is a scheme, i : Y ⟶ X a closed immersion, D^b(X) the bounded derived category of
QCoh(X). (Q1) Is the slice category D^b(X)_{/i_*O_Y} equivalent to D^b(QCoh(X)_{/i_*O_Y})?
(Q2) Is there any characterisation of D^b(X)_{/i_*O_Y}? (Q3) What happens for derived schemes, at the
level of infinity-categories?

What is stated here. The answers to Q1 and Q2, in the setting of the source (every scheme X, every closed
immersion i), with F = i_*O_Y, which is first shown to be quasi-coherent, as the source asserts.
Answer to Q1: no, except in the trivial case Y = ∅.
(a) The category QCoh(X)_{/F} carries a preadditive structure (let alone an abelian one, which is
    needed for its bounded derived category to be defined) if and only if Y is empty.
(b) If D^b(X)_{/F} is equivalent to D^b(A) for some abelian category A, then Y is empty.
(c) More generally, if D^b(X)_{/F} is equivalent to some preadditive category, then Y is empty.
(d) If Y is empty, both slices are trivial: the forgetful functors QCoh(X)_{/F} ⥤ QCoh(X) and
    D^b(X)_{/F} ⥤ D^b(X) are equivalences.
Answer to Q2, a characterisation valid for every Y:
(e) D^b(X)_{/F} is the localization of the slice K^b(QCoh(X))_{/F[0]} of the bounded homotopy category at
    the quasi-isomorphisms: one may slice first and derive afterwards, provided that one slices complexes
    (up to homotopy) over F[0], and not the category of sheaves over F.

Whose result. The obstruction behind (a), (b), (c), that in a slice the initial object 0 and the final
object differ unless F = 0, is the remark of the commenter Z.M in the thread, here carried out for
quasi-coherent sheaves and for D^b(X) themselves. The thread has no posted answer; (e) is a standard
calculus of fractions argument written for this edition.

What the earlier statement got wrong. It was a remark on slices of an arbitrary category with zero morphisms,
with no scheme, no closed immersion, no QCoh(X), no D^b(X) and no characterisation of the slice.

What is NOT covered: Q3 (derived schemes and infinity-categories); nor is anything claimed about the slice
of the category of complexes before passing to homotopy classes of maps.

Conventions. O_X-modules are Mathlib's `X.Modules`, quasi-coherence is Mathlib's `IsQuasicoherent`, and
QCoh(X) is the full subcategory. D^b(X) is K^b(QCoh(X)), cochain complexes of quasi-coherent sheaves that vanish
outside a finite range of degrees, modulo homotopy, localized at the quasi-isomorphisms. Since the inclusion
of QCoh(X) in the category of all O_X-modules is exact and reflects isomorphisms, a map of complexes in
QCoh(X) is a quasi-isomorphism exactly when it is one as a map of complexes of O_X-modules, and this is how
quasi-isomorphisms are defined below. F[0] is F placed in degree 0. D^b(A) for an abelian category A is
Mathlib's `DerivedCategory.Bounded A`.
-/

namespace OMA.S_mo_496416_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w w'

/-- The property of an `O_X`-module of being quasi-coherent. -/
def isQCoh (X : Scheme.{u}) : ObjectProperty X.Modules := fun M => M.IsQuasicoherent

/-- The category `QCoh(X)` of quasi-coherent `O_X`-modules. -/
abbrev QCoh (X : Scheme.{u}) := (isQCoh X).FullSubcategory

/-- `QCoh(X)` has a zero object (the zero module, as the free module on the empty set); this is needed in
order to speak of complexes concentrated in one degree. -/
instance hasZeroObjectQCoh (X : Scheme.{u}) : HasZeroObject (QCoh X) := by
  have hz : IsZero (C := X.Modules)
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} Empty)) :=
    (IsZero.iff_id_eq_zero (C := SheafOfModules X.ringCatSheaf) _).2
      (Sigma.hom_ext _ _ fun i => i.down.elim)
  have hq : isQCoh X (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} Empty)) := by
    unfold isQCoh
    infer_instance
  exact ⟨⟨_, hq⟩, IsZero.of_full_of_faithful_of_isZero (isQCoh X).ι _ hz⟩

/-- Bounded complexes: the cochain complex vanishes in degrees `< a` and `> b` for some `a`, `b`. -/
def isBounded (X : Scheme.{u}) : ObjectProperty (HomotopyCategory (QCoh X) (.up ℤ)) :=
  fun K => ∃ a b : ℤ, CochainComplex.IsStrictlyGE K.as a ∧ CochainComplex.IsStrictlyLE K.as b

/-- The bounded homotopy category `K^b(QCoh(X))`. -/
abbrev Kb (X : Scheme.{u}) := (isBounded X).FullSubcategory

/-- The quasi-isomorphisms of `K^b(QCoh(X))`: the morphisms which induce isomorphisms on all cohomology
sheaves. -/
def qis (X : Scheme.{u}) : MorphismProperty (Kb X) :=
  (HomotopyCategory.quasiIso X.Modules (.up ℤ)).inverseImage
    ((isBounded X).ι ⋙ (isQCoh X).ι.mapHomotopyCategory (.up ℤ))

/-- The bounded derived category `D^b(X) = D^b(QCoh(X))`. -/
noncomputable abbrev Db (X : Scheme.{u}) := (qis X).Localization

/-- The localization functor `K^b(QCoh(X)) ⥤ D^b(X)`. -/
noncomputable abbrev toDb (X : Scheme.{u}) : Kb X ⥤ Db X := (qis X).Q

/-- The complex `F[0]`, that is `F` placed in degree `0`, as an object of `K^b(QCoh(X))`. -/
noncomputable def deg0 {X : Scheme.{u}} (F : QCoh X) : Kb X :=
  ⟨(HomotopyCategory.quotient _ _).obj ((HomologicalComplex.single _ (.up ℤ) 0).obj F), 0, 0,
    inferInstanceAs
      (CochainComplex.IsStrictlyGE ((HomologicalComplex.single _ (.up ℤ) 0).obj F) 0),
    inferInstanceAs
      (CochainComplex.IsStrictlyLE ((HomologicalComplex.single _ (.up ℤ) 0).obj F) 0)⟩

/-- The `O_X`-module `i_* O_Y`. -/
noncomputable def pushforwardStructureSheaf {X Y : Scheme.{u}} (i : Y ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf)

/-- For every closed immersion `i : Y ⟶ X`, the module `F = i_* O_Y` is quasi-coherent, and (a) to (e) of
the header hold: `QCoh(X)_{/F}` is preadditive only for empty `Y`; `D^b(X)_{/F}` is not the bounded derived
category of an abelian category, nor any preadditive category, unless `Y` is empty; for empty `Y` both
slices are the whole categories; and always `D^b(X)_{/F}` is the localization of `K^b(QCoh(X))_{/F[0]}` at
the quasi-isomorphisms, by the functor induced by `K^b(QCoh(X)) ⥤ D^b(X)`. -/
theorem main : ∀ {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i],
    ∃ h : isQCoh X (pushforwardStructureSheaf i),
      let F : QCoh X := ⟨pushforwardStructureSheaf i, h⟩
      (Nonempty (Preadditive (Over F)) ↔ IsEmpty Y) ∧
      (∀ (A : Type v) [Category.{w} A] [Abelian A] [HasDerivedCategory.{w'} A],
        Nonempty (Over ((toDb X).obj (deg0 F)) ≌ DerivedCategory.Bounded A) → IsEmpty Y) ∧
      (∀ (A : Type v) [Category.{w} A] [Preadditive A],
        Nonempty (Over ((toDb X).obj (deg0 F)) ≌ A) → IsEmpty Y) ∧
      (IsEmpty Y → (Over.forget F).IsEquivalence ∧
        (Over.forget ((toDb X).obj (deg0 F))).IsEquivalence) ∧
      (Over.post (X := deg0 F) (toDb X)).IsLocalization
        ((qis X).inverseImage (Over.forget (deg0 F))) := by sorry

end OMA.S_mo_496416_c2
