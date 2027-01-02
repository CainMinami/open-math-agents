-- corrects: mo-492323-c2
import Mathlib

/-!
MathOverflow 492323, Is there a model category structure for C-homotopy?
https://mathoverflow.net/questions/492323

The previous edition `mo-492323-c2` only addressed C-homotopy equivalences on
`TopCat.{0}`. The source question asks whether there exists a Quillen model
category structure whose weak equivalences are C-homotopy equivalences on any
of five categories of spaces:
1. Topological spaces (`TopCat.{0}`),
2. Compactly generated topological spaces (`CompactlyGenerated.{0, 0}`),
3. Compactly generated weakly Hausdorff topological spaces (`CGWH`),
4. Condensed sets (`CondensedSetCS`),
5. Locales (`Locale.{0}`),
and also asks the same question for pseudo-homotopy (restricting the parameter
space `Z` to be a compact connected metric space).

For condensed sets we use the Clausen-Scholze definition (sheaves on
`CompHaus.{0}` valued in `Type 0` that are left Kan extensions from
`κ`-small compact Hausdorff spaces for some uncountable strong limit cardinal
`κ`, expressed via the filtered colimit characterization), matching the small
universe `Type 0` of the other four categories.

The `TopCat.{0}` C-homotopy case and the marking-and-extension obstruction
strategy build on `mo-492323-c2`.
-/

namespace OMA.S_mo_492323_c3

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

/-- A topological space is weakly Hausdorff if every continuous image of a
compact Hausdorff space is closed. -/
def IsWeaklyHausdorff (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(K, X)),
    IsClosed (Set.range f)

/-- The category of small compactly generated weakly Hausdorff spaces, as a full
subcategory of `CompactlyGenerated.{0, 0}`. -/
abbrev CGWH : Type 1 :=
  ObjectProperty.FullSubcategory
    (fun X : CompactlyGenerated.{0, 0} => IsWeaklyHausdorff X)

/-- The canonical embedding of small topological spaces into sheaves on
`CompHaus.{0}` valued in `Type 0`. -/
noncomputable abbrev topToSheaf0 :
    TopCat.{0} ⥤ Sheaf (coherentTopology CompHaus.{0}) (Type 0) :=
  topCatToSheafCompHausLike.{0, 0} (fun _ => True)
    (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 0 2).mp)

/-- A sheaf on `CompHaus.{0}` valued in `Type 0` is a Clausen-Scholze condensed
set if it is the left Kan extension of its restriction to `κ`-small compact
Hausdorff spaces for some uncountable strong limit cardinal `κ`. Since the
comma category `(S ↓ CompHaus_{< κ})ᵒᵖ` is filtered for infinite `κ`, this is
equivalent to the filtered-colimit surjectivity and injectivity conditions
below. -/
def IsSmallCondensed (F : Sheaf (coherentTopology CompHaus.{0}) (Type 0)) : Prop :=
  ∃ κ : Cardinal.{0}, Cardinal.aleph0 < κ ∧
    (∀ μ : Cardinal.{0}, μ < κ → (2 : Cardinal.{0}) ^ μ < κ) ∧
    ∀ S : CompHaus.{0},
      (∀ x : F.obj.obj ⟨S⟩,
        ∃ (T : CompHaus.{0}), Cardinal.mk T < κ ∧
          ∃ (u : S ⟶ T) (y : F.obj.obj ⟨T⟩), F.obj.map u.op y = x) ∧
      (∀ (T₁ T₂ : CompHaus.{0}), Cardinal.mk T₁ < κ → Cardinal.mk T₂ < κ →
        ∀ (u₁ : S ⟶ T₁) (u₂ : S ⟶ T₂) (y₁ : F.obj.obj ⟨T₁⟩) (y₂ : F.obj.obj ⟨T₂⟩),
          F.obj.map u₁.op y₁ = F.obj.map u₂.op y₂ →
          ∃ (T₃ : CompHaus.{0}), Cardinal.mk T₃ < κ ∧
            ∃ (u₃ : S ⟶ T₃) (p₁ : T₃ ⟶ T₁) (p₂ : T₃ ⟶ T₂),
              u₃ ≫ p₁ = u₁ ∧ u₃ ≫ p₂ = u₂ ∧ F.obj.map p₁.op y₁ = F.obj.map p₂.op y₂)

/-- The category of Clausen-Scholze condensed sets. -/
abbrev CondensedSetCS : Type 1 :=
  ObjectProperty.FullSubcategory IsSmallCondensed

/-- Categorical connectedness: an object `Z` is not initial, and every morphism
from `Z` to a binary coproduct of a terminal object with itself factors through
one of the two coproduct inclusions. -/
def IsCatConnected {C : Type*} [Category C] (Z : C) : Prop :=
  (¬ Nonempty (IsInitial Z)) ∧
  ∀ (T B : C), IsTerminal T → ∀ (inl inr : T ⟶ B),
    IsColimit (BinaryCofan.mk inl inr) →
    ∀ (φ : Z ⟶ B), (∃ t : Z ⟶ T, φ = t ≫ inl) ∨ (∃ t : Z ⟶ T, φ = t ≫ inr)

/-- A locale is connected if its frame of opens is nontrivial and has no
nontrivial complemented elements. -/
def IsConnectedLocale (Z : Locale.{0}) : Prop :=
  Nontrivial Z ∧ ∀ u v : Z, u ⊓ v = ⊥ → u ⊔ v = ⊤ → u = ⊥ ∨ v = ⊥

/-- Two morphisms `f g : X ⟶ Y` in a category `C` are homotopic parametrized by
an object satisfying `Param` if there exist a parameter object `Z` with
`Param Z`, two global points `z₀ z₁ : T ⟶ Z` from a terminal object `T`, a
binary product `P` of `Z` and `X`, and a morphism `h : P ⟶ Y` restricting to
`f` at `z₀` and to `g` at `z₁`. -/
def CatHomotopicVia {C : Type*} [Category C] (Param : C → Prop)
    {X Y : C} (f g : X ⟶ Y) : Prop :=
  ∃ (Z T P : C), Param Z ∧ Nonempty (IsTerminal T) ∧
    ∃ (z₀ z₁ : T ⟶ Z) (tX : X ⟶ T) (π₁ : P ⟶ Z) (π₂ : P ⟶ X),
      Nonempty (IsLimit (BinaryFan.mk π₁ π₂)) ∧
      ∃ (i₀ i₁ : X ⟶ P) (h : P ⟶ Y),
        i₀ ≫ π₁ = tX ≫ z₀ ∧ i₀ ≫ π₂ = 𝟙 X ∧
        i₁ ≫ π₁ = tX ≫ z₁ ∧ i₁ ≫ π₂ = 𝟙 X ∧
        i₀ ≫ h = f ∧ i₁ ≫ h = g

/-- A morphism `f : X ⟶ Y` is a homotopy equivalence with respect to parameter
class `Param` if it has a two-sided inverse up to `CatHomotopicVia Param`. -/
def CatHomotopyEquivVia {C : Type*} [Category C] (Param : C → Prop)
    {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X,
    CatHomotopicVia Param (g ≫ f) (𝟙 Y) ∧
    CatHomotopicVia Param (f ≫ g) (𝟙 X)

/-- Existence of a Quillen model category structure on `C` whose weak
equivalences are precisely the `Param`-homotopy equivalences. -/
def HasModelStructureWith (C : Type*) [Category C] (Param : C → Prop) : Prop :=
  ∃ M : ModelCategory C,
    letI : ModelCategory C := M
    ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence f ↔ CatHomotopyEquivVia Param f

/-- Compact connected metrizable parameter objects in `TopCat.{0}`. -/
def IsContinuumTop (Z : TopCat.{0}) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    ConnectedSpace M ∧ Nonempty (Z ≅ TopCat.of M)

/-- Compact connected metrizable parameter objects in `CompactlyGenerated.{0, 0}`. -/
def IsContinuumCG (Z : CompactlyGenerated.{0, 0}) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    ConnectedSpace M ∧ Nonempty (Z.toTop ≅ TopCat.of M)

/-- Compact connected metrizable parameter objects in `CGWH`. -/
def IsContinuumCGWH (Z : CGWH) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    ConnectedSpace M ∧ Nonempty (Z.obj.toTop ≅ TopCat.of M)

/-- Compact connected metrizable parameter objects in `CondensedSetCS`. -/
def IsContinuumCS (Z : CondensedSetCS) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    ConnectedSpace M ∧ Nonempty (Z.obj ≅ topToSheaf0.obj (TopCat.of M))

/-- Compact connected metrizable parameter objects in `Locale.{0}`. -/
def IsContinuumLocale (Z : Locale.{0}) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
    ConnectedSpace M ∧ Nonempty (Z ≅ topToLocale.obj (TopCat.of M))

/-- Does any of the five categories of spaces (topological spaces, compactly
generated spaces, compactly generated weakly Hausdorff spaces, condensed sets,
or locales) admit a Quillen model category structure whose weak equivalences
are either C-homotopy equivalences or pseudo-homotopy equivalences? -/
theorem main :
    HasModelStructureWith TopCat.{0} (fun Z => ConnectedSpace Z) ∨
    HasModelStructureWith CompactlyGenerated.{0, 0} (fun Z => ConnectedSpace Z) ∨
    HasModelStructureWith CGWH (fun Z => ConnectedSpace Z.obj) ∨
    HasModelStructureWith CondensedSetCS IsCatConnected ∨
    HasModelStructureWith Locale.{0} IsConnectedLocale ∨
    HasModelStructureWith TopCat.{0} IsContinuumTop ∨
    HasModelStructureWith CompactlyGenerated.{0, 0} IsContinuumCG ∨
    HasModelStructureWith CGWH IsContinuumCGWH ∨
    HasModelStructureWith CondensedSetCS IsContinuumCS ∨
    HasModelStructureWith Locale.{0} IsContinuumLocale := by
  sorry

end OMA.S_mo_492323_c3
