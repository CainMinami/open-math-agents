-- corrects: mo-346179-c2
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Deligne's internal characterization of Tannakian categories — gluing of algebras

Source: https://mathoverflow.net/questions/346179

In the final stage of the proof of Deligne's internal characterization of Tannakian categories
(Théorème 7.1 of Catégories tannakiennes), one works in a cocomplete tensor category `C`
(such as the ind-completion of an essentially small Tannakian category) in which each object `X`
admits a commutative ring object `A_X` trivializing it as an `A_X`-module:
`A_X ⊗ X ≅ A_X^{⊕ dim X}`. The question asks how to construct a single commutative ring object
`B` in `C` simultaneously trivializing every `X` (i.e. `X ⊗ B ≅ B^{⊕ dim X}`), noting that the
direct sum `⨁_X A_X` need not even be a commutative ring. The comments point to the filtered
colimit of finite tensor products `colim_{J ⊆ S finite} ⨂_{X ∈ J} A_X` over a small generating
or representing family `S`.

What was missing in `mo-346179-c2`:
1. `mo-346179-c2` only proved the binary finite gluing step `A ⊗ A'` for two objects `X`, `Y`;
   it did not construct a single commutative ring `B` simultaneously for an arbitrary small family
   of objects via the filtered colimit of finite tensor products.
2. `mo-346179-c2` only established object isomorphisms `X ⊗ B ≅ B^{⊕ d}` without checking
   compatibility with the `B`-module structure (`ModObj` / `IsModHom`).
3. `mo-346179-c2` did not address non-vanishing (`B ≠ 0`, i.e. `¬ IsZero B`), which is needed
   so that the trivializing ring is not the zero ring.

This edition states the full categorical theorem for an arbitrary locally small cocomplete
symmetric monoidal preadditive category `C` with finite biproducts in which `tensorLeft Y`
preserves filtered colimits, and any small family `(X i)_{i : I}` (such as a set of
representatives of isomorphism classes of an essentially small Tannakian subcategory, or a set
of tensor generators; a small cocomplete preadditive category would be trivial by Freyd's
theorem). Given commutative monoid objects `A i` and left `A i`-module isomorphisms
`A i ⊗ X i ≅ (A i)^{⊕ d i}`, there exists a single commutative monoid object `B` in `C` such that:
1. `B` is the categorical coproduct of the commutative monoid objects `A i` (carrying monoid
   homomorphisms `ι i : A i ⟶ B` with the universal property in commutative monoids, realized as
   the filtered colimit of finite tensor products).
2. For every `i : I`, both `B ⊗ X i ≅ B^{⊕ d i}` and `X i ⊗ B ≅ B^{⊕ d i}` hold as isomorphisms
   of left `B`-modules (`IsModHom B`).
3. Under Grothendieck's axiom `AB5OfSize.{v, v} C`, flatness of tensoring
   (`∀ Y, (tensorLeft Y).PreservesMonomorphisms`), and monomorphic unit maps
   (`∀ i, Mono η[A i]`), the unit map `η[B] : 𝟙_ C ⟶ B` is a monomorphism, and hence
   `¬ IsZero (𝟙_ C) → ¬ IsZero B`.
-/

open CategoryTheory MonoidalCategory Limits MonObj

universe u v

namespace OMA.S_mo_346179_c3

/-- The canonical left `A`-module structure on `A ⊗ X`, acting by multiplication on the left. -/
abbrev leftTensorModObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (A : C) [MonObj A] (X : C) : ModObj A (A ⊗ X) where
  smul := (α_ A A X).inv ≫ (μ[A] ▷ X)
  one_smul := by
    change (η[A] ▷ (A ⊗ X)) ≫ (α_ A A X).inv ≫ (μ[A] ▷ X) = (λ_ (A ⊗ X)).hom
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    simp
  mul_smul := by
    change (μ[A] ▷ (A ⊗ X)) ≫ (α_ A A X).inv ≫ (μ[A] ▷ X) =
      (α_ A A (A ⊗ X)).hom ≫ (A ◁ ((α_ A A X).inv ≫ (μ[A] ▷ X))) ≫ (α_ A A X).inv ≫ (μ[A] ▷ X)
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc,
      comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    have hpent : (α_ (A ⊗ A) A X).inv ≫ (α_ A A A).hom ▷ X =
        (α_ A A (A ⊗ X)).hom ≫ A ◁ (α_ A A X).inv ≫ (α_ A (A ⊗ A) X).inv := by
      monoidal
    rw [← Category.assoc (α_ (A ⊗ A) A X).inv, hpent]
    simp only [Category.assoc]

/-- The canonical left `A`-module structure on `X ⊗ A` in a braided monoidal category,
transported from `A ⊗ X` along the braiding `β_ A X`. -/
abbrev rightTensorModObj {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] (X : C) : ModObj A (X ⊗ A) :=
  letI : ModObj A (A ⊗ X) := leftTensorModObj A X
  letI : IsMonHom (Iso.refl A).hom := inferInstanceAs (IsMonHom (𝟙 A))
  ModObj.ofIso (Iso.refl A) (β_ A X)

/-- The canonical left `A`-module structure on the finite biproduct `A^{⊕ d}`,
acting componentwise by left multiplication. -/
noncomputable abbrev biproductModObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (A : C) [MonObj A] (d : ℕ) : ModObj A (⨁ fun _ : Fin d => A) where
  smul := ∑ k : Fin d,
    (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k
  one_smul := by
    change (η[A] ▷ _) ≫ (∑ k : Fin d,
      (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k) =
      (λ_ _).hom
    rw [Preadditive.comp_sum]
    have hterm : ∀ k : Fin d,
        (η[A] ▷ _) ≫ (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫
          biproduct.ι (fun _ : Fin d => A) k =
        (λ_ _).hom ≫ biproduct.π (fun _ : Fin d => A) k ≫ biproduct.ι (fun _ : Fin d => A) k := by
      intro k
      rw [← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc]
    simp_rw [hterm, ← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  mul_smul := by
    change (μ[A] ▷ _) ≫ (∑ k : Fin d,
      (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k) =
      (α_ A A _).hom ≫ (A ◁ (∑ j : Fin d,
        (A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) j)) ≫
      (∑ k : Fin d,
        (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k)
    have hwl : (A ◁ (∑ j : Fin d,
        (A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) j)) =
        ∑ j : Fin d, A ◁ ((A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫
          biproduct.ι (fun _ : Fin d => A) j) :=
      (tensorLeft A).map_sum _ _
    rw [Preadditive.comp_sum, hwl, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    have hinner : ∀ j : Fin d,
        (α_ A A _).hom ≫
          (A ◁ ((A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k)) ≫
          (A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) j =
        if k = j then
          (μ[A] ▷ _) ≫ (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k
        else 0 := by
      intro j
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc (f := biproduct.ι _ k) (g := biproduct.π _ j),
        biproduct.ι_π]
      split_ifs with h
      · subst h
        simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
          MonObj.mul_assoc_assoc]
      · simp
    simp_rw [hinner]
    simp

/-- `X` is left-trivialized of rank `d` by `A` when `A ⊗ X ≅ A^{⊕ d}` as left `A`-modules. -/
def IsLeftTrivializedBy {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (A : C) [MonObj A] (X : C) (d : ℕ) : Prop :=
  letI : ModObj A (A ⊗ X) := leftTensorModObj A X
  letI : ModObj A (⨁ fun _ : Fin d => A) := biproductModObj A d
  ∃ e : A ⊗ X ≅ ⨁ fun _ : Fin d => A, IsModHom A e.hom

/-- `X` is right-trivialized of rank `d` by `A` when `X ⊗ A ≅ A^{⊕ d}` as left `A`-modules. -/
def IsRightTrivializedBy {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (A : C) [MonObj A] (X : C) (d : ℕ) : Prop :=
  letI : ModObj A (X ⊗ A) := rightTensorModObj A X
  letI : ModObj A (⨁ fun _ : Fin d => A) := biproductModObj A d
  ∃ e : X ⊗ A ≅ ⨁ fun _ : Fin d => A, IsModHom A e.hom

/-- Simultaneous gluing of trivializing commutative ring objects in a cocomplete symmetric
monoidal preadditive category, with coproduct universal property, `B`-module trivializations
on both sides, and non-vanishing under AB5, flatness, and monomorphic unit maps. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
      [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] [HasColimits C]
      [∀ Y : C, PreservesFilteredColimitsOfSize.{v, v} (tensorLeft Y)]
      (I : Type v) (X : I → C) (d : I → ℕ)
      (A : I → C) [∀ i, MonObj (A i)] [∀ i, IsCommMonObj (A i)],
      (∀ i : I, IsLeftTrivializedBy (A i) (X i) (d i)) →
      ∃ (B : C) (_ : MonObj B),
        IsCommMonObj B ∧
        (∃ ι : ∀ i : I, A i ⟶ B,
          (∀ i, IsMonHom (ι i)) ∧
          (∀ (R : C) [MonObj R] [IsCommMonObj R] (f : ∀ i : I, A i ⟶ R) [∀ i, IsMonHom (f i)],
            ∃! Φ : B ⟶ R, IsMonHom Φ ∧ ∀ i, ι i ≫ Φ = f i)) ∧
        (∀ i : I, IsLeftTrivializedBy B (X i) (d i)) ∧
        (∀ i : I, IsRightTrivializedBy B (X i) (d i)) ∧
        (AB5OfSize.{v, v} C →
          (∀ Y : C, (tensorLeft Y).PreservesMonomorphisms) →
          (∀ i : I, Mono η[A i]) →
          Mono η[B] ∧ (¬ IsZero (𝟙_ C) → ¬ IsZero B)) := by
  sorry

end OMA.S_mo_346179_c3
