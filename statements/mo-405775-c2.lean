-- corrects: mo-405775
import Mathlib

/-!
MathOverflow 405775. Test the proposed enriched pullback characterization
in frames, regarded as thin Bénabou cosmoi (tensor = meet, unit = top).
A counterexample here rules out the characterization for general cosmoi.
All parallel arrows agree, so enriched naturality squares commute automatically.
-/

namespace OMA.S_mo_405775_c2

variable {V : Type} [CompleteLattice V] {I C : Type}

/-- Closedness for the cartesian tensor. Completeness and cocompleteness
are supplied by the complete lattice. -/
def ClosedBase (V : Type) [CompleteLattice V] : Prop :=
  ∀ a b : V, ∃ h : V, ∀ u : V, u ≤ h ↔ u ⊓ a ≤ b

/-- The unit and composition of a category enriched over a frame. -/
structure VCat (V : Type) [CompleteLattice V] (X : Type) where
  hom : X → X → V
  ident : ∀ x, hom x x = ⊤
  comp : ∀ x y z, hom x y ⊓ hom y z ≤ hom x z

/-- The weight functor law is transposed along the internal hom adjunction. -/
structure Data (A : VCat V I) (B : VCat V C) where
  W : I → V
  D : I → C
  weight : ∀ i j, A.hom i j ⊓ W i ≤ W j
  diagram : ∀ i j, A.hom i j ≤ B.hom (D i) (D j)

variable {A : VCat V I} {B : VCat V C} (F : Data A B)

/-- A cone is the unique possible transformation W ⇒ B(T,D-), when it exists. -/
def Cone (T : C) : Prop := ∀ i, F.W i ≤ B.hom T (F.D i)

/-- In the enriched slice the triangle condition is automatic by thinness.
The pullback hom is B(S,T), since composition already maps it into
[I,V](B(T,D-),B(S,D-)). We use arrows from the source tip to the target tip. -/
def ConeCategory : VCat V {T : C // Cone F T} where
  hom S T := B.hom S.val T.val
  ident S := B.ident S.val
  comp S T R := B.comp S.val T.val R.val

def TerminalCone (L : {T : C // Cone F T}) : Prop :=
  ∀ S, (ConeCategory F).hom S L = ⊤

/-- Enriched representation B(T,L) ≅ [I,V](W,B(T,D-)).
Test the end against every object U of V. Its projections are precisely
the inequalities on the right, by closedness and thinness. -/
def WeightedLimit (L : C) : Prop :=
  ∀ (T : C) (U : V), U ≤ B.hom T L ↔ ∀ i, U ⊓ F.W i ≤ B.hom T (F.D i)

/-- Weighted limits give enriched terminal cones in every frame.
Conversely, the proposed cone category can have a terminal object
even though the weighted limit does not exist at any tip. -/
theorem main :
    (∀ (V : Type) [CompleteLattice V], ClosedBase V →
      ∀ (I C : Type) (A : VCat V I) (B : VCat V C) (F : Data A B) (L : C),
        WeightedLimit F L → ∃ h : Cone F L, TerminalCone F ⟨L, h⟩) ∧
    (∃ (A : VCat (Set Bool) Unit) (B : VCat (Set Bool) Bool) (F : Data A B),
      ClosedBase (Set Bool) ∧ (∃ L, TerminalCone F L) ∧ ¬ ∃ L, WeightedLimit F L) := by sorry

end OMA.S_mo_405775_c2
