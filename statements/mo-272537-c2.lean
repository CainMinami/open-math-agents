-- corrects: mo-272537
import Mathlib

/-!
MathOverflow 272537, https://mathoverflow.net/questions/272537

Finite biproducts supply the additive structure missing from the parent.
We ask for pullbacks along strong epimorphisms in the sense specified
in the question, and also for regular epi–mono factorizations.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace OMA.S_mo_272537_c2

/-- Palamodov's condition on an additive category with kernels and cokernels. -/
def IsPalamodovSemiAbelian (C : Type 1) [Category.{0} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B),
    Mono (coimageImageComparison f) ∧ Epi (coimageImageComparison f)

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C]
      [HasFiniteBiproducts C] [HasKernels C] [HasCokernels C],
      IsPalamodovSemiAbelian C →
        (∀ {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y),
          StrongEpi f → HasPullback f g) ∧
        (∀ {X Y : C} (f : X ⟶ Y),
          ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y),
            IsRegularEpi e ∧ Mono m ∧ e ≫ m = f) := by
  sorry

end OMA.S_mo_272537_c2
