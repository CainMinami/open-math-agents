-- corrects: mo-272537-c2
import Mathlib

/-!
MathOverflow 272537, https://mathoverflow.net/questions/272537

In Palamodov's sense (as used by Wengenroth), an additive category with kernels and cokernels is
semi-abelian if for every morphism `f`, the canonical comparison morphism
`coimageImageComparison f : coimage f ⟶ image f` is both a monomorphism and an epimorphism.
The source post asks:
1. Are Palamodov semi-abelian categories regular (even in the weakest sense regarding limits,
   requiring only pullbacks along strong epimorphisms)?
2. If not, do they have regular epi–mono factorizations?

`mo-272537-c2` formalized only the existence of pullbacks along strong epimorphisms and the
existence of regular epi–mono factorizations (for `C : Type 1` with `Category.{0}`), omitting
pullback stability of regular epimorphisms, which is essential to regularity.

`mo-272537-c3` fixes both omissions: it works in arbitrary universes `Type u` with
`Category.{v}`, defines `IsWeaklyRegular` to include pullback stability of regular epimorphisms
(`(MorphismProperty.regularEpi C).IsStableUnderBaseChange`), and states the complete answer:
1. Not every Palamodov semi-abelian category is weakly regular (regular epimorphisms need not
   be stable under pullback).
2. Every Palamodov semi-abelian category has pullbacks along strong epimorphisms and admits
   regular epi–mono factorizations (generalizing the positive statement from `mo-272537-c2` to
   arbitrary universes).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.S_mo_272537_c3

universe v u

/-- Palamodov's condition on an additive category with kernels and cokernels: every morphism's
canonical coimage–image comparison is both monic and epic. -/
def IsPalamodovSemiAbelian (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B),
    Mono (coimageImageComparison f) ∧ Epi (coimageImageComparison f)

/-- Weakest sense of a regular category with respect to limits: pullbacks along strong
epimorphisms exist, every morphism admits a regular epi–mono factorization, and regular
epimorphisms are stable under pullback. -/
def IsWeaklyRegular (C : Type u) [Category.{v} C] : Prop :=
  (∀ {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y), StrongEpi f → HasPullback f g) ∧
  (∀ {X Y : C} (f : X ⟶ Y),
    ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y), IsRegularEpi e ∧ Mono m ∧ e ≫ m = f) ∧
  (MorphismProperty.regularEpi C).IsStableUnderBaseChange

theorem main :
    (¬ ∀ (C : Type u) [Category.{v} C] [Preadditive C]
      [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C],
        IsPalamodovSemiAbelian C → IsWeaklyRegular C) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C]
      [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C],
        IsPalamodovSemiAbelian C →
          (∀ {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y),
            StrongEpi f → HasPullback f g) ∧
          (∀ {X Y : C} (f : X ⟶ Y),
            ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y),
              IsRegularEpi e ∧ Mono m ∧ e ≫ m = f)) := by
  sorry

end OMA.S_mo_272537_c3
