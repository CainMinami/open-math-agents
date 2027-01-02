-- corrects: mo-352463-c2
import Mathlib

/-!
# Semi-abelian categories and the octahedral axiom in group theory

Source: https://mathoverflow.net/questions/352463

The MathOverflow question observes that two standard group-theoretic results — the third
isomorphism theorem (`A ◁ B ◁ C`, `A ◁ C` implying `C/B ≅ (C/A)/(B/A)`) and the exercise that
`X ◁ Z`, `Y ◁ Z`, `X ∩ Y = 1` imply `(Z/X)/Y ≅ (Z/Y)/X` — can both be drawn as 3 × 3 diagrams
with short exact rows and columns, and asks for a general categorical framework (such as
semi-abelian categories) that includes groups and abelian categories and supports an analogue
of the octahedral axiom explaining their common structure.

The prior edition `mo-352463-c2` formalized only a right-exact (cokernel-only) analogue in
arbitrary categories with zero morphisms together with the group isomorphisms; it omitted
kernels, normal monomorphisms, short exactness of the rows and columns of the 3 × 3 diagrams,
and any semi-abelian categorical framework. We retain the concrete `GrpCat` helper setup
(`inc`, `proj`, `residual`, `groupZeros`) from `mo-352463-c2` and supply the full framework:

1. The textbook definition of a semi-abelian category (`SemiAbelian`: pointed, finitely complete,
   binary coproducts, regular, Barr-exact, and Bourn-protomodular), built directly on Mathlib's
   `HasZeroObject`, `HasBinaryCoproducts`, `Regular`, `IsEquivalenceRelation`, and
   `IsEffectiveEquivalenceRelation`.
2. Both `GrpCat.{0}` and every `Abelian` category are semi-abelian.
3. In every semi-abelian category:
   - every normal monomorphism fits into a short exact sequence (`NormalMonosHaveShortExactSeq`);
   - the full octahedral axiom holds for composable normal monomorphisms, producing a short exact
     sequence (both kernel and cokernel) on the cokernels (`OctahedralAxiom`);
   - any two normal subobjects `X, Y` of `Z` with intersection `I` fit into a commutative 3 × 3
     diagram whose three rows and three columns are all short exact (`ThreeByThree`), specializing
     to the second diagram when `I` is zero and to the third isomorphism theorem when `X ≤ Y`.
4. Instantiation in `GrpCat.{0}` gives full short exactness of all rows and columns of both group
   diagrams together with the unique comparison isomorphisms.
-/

namespace OMA.S_mo_352463_c3

open CategoryTheory CategoryTheory.Limits

/-- Universal property of a kernel `f : A ⟶ B` of `g : B ⟶ D` in a category with zero morphisms. -/
def IsKernel {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  f ≫ g = 0 ∧ ∀ (T : C) (t : T ⟶ B), t ≫ g = 0 → ∃! u : T ⟶ A, u ≫ f = t

/-- Universal property of a cokernel `g : B ⟶ D` of `f : A ⟶ B` in a category with zero morphisms. -/
def IsCokernel {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  f ≫ g = 0 ∧ ∀ (T : C) (t : B ⟶ T), f ≫ t = 0 → ∃! u : D ⟶ T, g ≫ u = t

/-- A short exact sequence `0 → A → B → D → 0`: `f` is a kernel of `g` and `g` is a cokernel of `f`. -/
def ShortExactSeq {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  IsKernel f g ∧ IsCokernel f g

/-- A morphism `f : A ⟶ B` is a normal monomorphism if it is the kernel of some morphism. -/
def IsNormalMono {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    {A B : C} (f : A ⟶ B) : Prop :=
  ∃ (Z : C) (h : B ⟶ Z), IsKernel f h

/-- A Barr-exact category is a regular category in which every internal equivalence relation is
effective. -/
class BarrExact (C : Type 1) [Category.{0} C] extends Regular C where
  isEffective {R A : C} (p₁ p₂ : R ⟶ A) [IsEquivalenceRelation p₁ p₂] :
    IsEffectiveEquivalenceRelation p₁ p₂

/-- A finitely complete category is Bourn-protomodular if for every split epimorphism
`(p : E ⟶ Y, s : Y ⟶ E)` and every pullback `IsPullback p' f' f p`, the pair `(f', s)` is jointly
extremally epimorphic: any monomorphism into `E` factoring both `f'` and `s` is an isomorphism. -/
class Protomodular (C : Type 1) [Category.{0} C] [HasFiniteLimits C] : Prop where
  isIso_of_splitEpi_pullback {X Y E P M : C}
    (f : X ⟶ Y) (p : E ⟶ Y) (s : Y ⟶ E) (hs : s ≫ p = 𝟙 Y)
    (f' : P ⟶ E) (p' : P ⟶ X) (hpb : IsPullback p' f' f p)
    (m : M ⟶ E) [Mono m]
    (u : P ⟶ M) (hu : u ≫ m = f')
    (v : Y ⟶ M) (hv : v ≫ m = s) : IsIso m

/-- A semi-abelian category (Janelidze–Márki–Tholen): pointed, binary coproducts, Barr-exact
(hence finitely complete and regular), and Bourn-protomodular. -/
class SemiAbelian (C : Type 1) [Category.{0} C] extends
    HasZeroObject C, HasBinaryCoproducts C, BarrExact C, Protomodular C

/-- Every normal monomorphism fits into a short exact sequence. -/
def NormalMonosHaveShortExactSeq (C : Type 1) [Category.{0} C] [HasZeroMorphisms C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B), IsNormalMono f → ∃ (Q : C) (p : B ⟶ Q), ShortExactSeq f p

/-- The full octahedral axiom (Third Isomorphism Theorem) for short exact sequences: given
short exact sequences for `f : A ⟶ B`, `g : B ⟶ D`, and `f ≫ g : A ⟶ D`, there exist unique
morphisms `u : P ⟶ R` and `v : R ⟶ Q` making the triangles commute and forming a short exact
sequence `0 → P → R → Q → 0`. -/
def OctahedralAxiom (C : Type 1) [Category.{0} C] [HasZeroMorphisms C] : Prop :=
  ∀ {A B D P Q R : C} (f : A ⟶ B) (g : B ⟶ D)
    (p : B ⟶ P) (q : D ⟶ Q) (r : D ⟶ R),
    ShortExactSeq f p → ShortExactSeq g q → ShortExactSeq (f ≫ g) r →
    ∃! uv : (P ⟶ R) × (R ⟶ Q),
      p ≫ uv.1 = g ≫ r ∧ r ≫ uv.2 = q ∧ ShortExactSeq uv.1 uv.2

/-- The full 3 × 3 short-exact diagram for any two normal subobjects `x : X ⟶ Z` and `y : Y ⟶ Z`
with pullback `I`: all four squares commute, all three rows and all three columns are short exact,
and the diagram specializes to the disjoint case (`IsZero I`) and the nested case (`f ≫ y = x`). -/
def ThreeByThree (C : Type 1) [Category.{0} C] [HasZeroMorphisms C] : Prop :=
  ∀ {X Y Z Z_X Z_Y I : C}
    (x : X ⟶ Z) (p : Z ⟶ Z_X) (y : Y ⟶ Z) (q : Z ⟶ Z_Y)
    (i_X : I ⟶ X) (i_Y : I ⟶ Y),
    ShortExactSeq x p → ShortExactSeq y q → IsPullback i_X i_Y x y →
    ∃ (X' Y' Q : C)
      (e_X : X ⟶ X') (m_X : X' ⟶ Z_Y)
      (e_Y : Y ⟶ Y') (m_Y : Y' ⟶ Z_X)
      (r : Z_X ⟶ Q) (s : Z_Y ⟶ Q),
      e_X ≫ m_X = x ≫ q ∧
      e_Y ≫ m_Y = y ≫ p ∧
      p ≫ r = q ≫ s ∧
      ShortExactSeq i_X e_X ∧
      ShortExactSeq i_Y e_Y ∧
      ShortExactSeq m_Y r ∧
      ShortExactSeq m_X s ∧
      (IsZero I → IsIso e_X ∧ IsIso e_Y ∧ ShortExactSeq (y ≫ p) r ∧ ShortExactSeq (x ≫ q) s) ∧
      (∀ (f : X ⟶ Y), f ≫ y = x → IsIso i_X ∧ IsZero X' ∧ IsIso s)

abbrev proj {Z : Type} [Group Z] (X : Subgroup Z) [X.Normal] :
    GrpCat.of Z ⟶ GrpCat.of (Z ⧸ X) :=
  GrpCat.ofHom (QuotientGroup.mk' X)

abbrev inc {Z : Type} [Group Z] (X : Subgroup Z) : GrpCat.of X ⟶ GrpCat.of Z :=
  GrpCat.ofHom X.subtype

abbrev residual {Z : Type} [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal] :=
  proj (Y.map (QuotientGroup.mk' X))

abbrev mapToImage {Z : Type} [Group Z] (X Y : Subgroup Z) [X.Normal] :
    GrpCat.of Y ⟶ GrpCat.of (Y.map (QuotientGroup.mk' X)) :=
  GrpCat.ofHom
    (((QuotientGroup.mk' X).comp Y.subtype).codRestrict
      (Y.map (QuotientGroup.mk' X)) (fun y => ⟨y.1, y.2, rfl⟩))

instance groupZeros : HasZeroMorphisms GrpCat.{0} where
  zero X Y := ⟨GrpCat.ofHom (1 : X →* Y)⟩
  comp_zero := by intros; rfl
  zero_comp := by intro X Y Z f; apply GrpCat.ext; intro x; exact f.hom.map_one

theorem main :
    Nonempty (SemiAbelian GrpCat.{0}) ∧
    (∀ (C : Type 1) [Category.{0} C] [Abelian C], Nonempty (SemiAbelian C)) ∧
    (∀ (C : Type 1) [Category.{0} C] [SemiAbelian C] [HasZeroMorphisms C],
      NormalMonosHaveShortExactSeq C ∧
      OctahedralAxiom C ∧
      ThreeByThree C) ∧
    (∀ (Z : Type) [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal],
      ShortExactSeq (inc X) (proj X) ∧
      ShortExactSeq (inc Y) (proj Y) ∧
      ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) (residual X Y) ∧
      (∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅
          GrpCat.of ((Z ⧸ Y) ⧸ X.map (QuotientGroup.mk' Y)),
        (proj X ≫ residual X Y) ≫ e.hom = proj Y ≫ residual Y X) ∧
      (∀ h : X ≤ Y,
        ShortExactSeq (GrpCat.ofHom (Subgroup.inclusion h)) (mapToImage X Y) ∧
        (∃! v : GrpCat.of (Z ⧸ X) ⟶ GrpCat.of (Z ⧸ Y),
          proj X ≫ v = proj Y ∧ ShortExactSeq (inc (Y.map (QuotientGroup.mk' X))) v) ∧
        (∃! e : GrpCat.of ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X)) ≅ GrpCat.of (Z ⧸ Y),
          (proj X ≫ residual X Y) ≫ e.hom = proj Y)) ∧
      (X ⊓ Y = ⊥ →
        ShortExactSeq (inc Y ≫ proj X) (residual X Y) ∧
        ShortExactSeq (inc X ≫ proj Y) (residual Y X))) := by
  sorry

end OMA.S_mo_352463_c3
