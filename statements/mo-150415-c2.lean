-- corrects: mo-150415
import Mathlib

/-!
MathOverflow 150415, Weak equivalences of left Bousfield localizations.
https://mathoverflow.net/questions/150415

We give a necessary and sufficient factorization test involving only the two
input structures. The localization uses the left Quillen universal property.
Since S here contains the original weak equivalences and is closed under
two out of three, testing the derived functor on S amounts to testing S
between cofibrant objects, by taking cofibrant replacements.
-/

namespace OMA.S_mo_150415_c2
open CategoryTheory HomotopicalAlgebra Limits

variable {C : Type 1} [Category.{0} C]

noncomputable abbrev W (M : ModelCategory C) :=
  @weakEquivalences C _ M.categoryWithWeakEquivalences
noncomputable abbrev Cof (M : ModelCategory C) :=
  @cofibrations C _ M.categoryWithCofibrations
noncomputable abbrev Fib (M : ModelCategory C) :=
  @fibrations C _ M.categoryWithFibrations

def PreservesQuillenClasses {D : Type 1} [Category.{0} D]
    (A : ModelCategory C) (N : ModelCategory D) (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (i : X ⟶ Y), Cof A i →
    Cof N (F.map i) ∧ (W A i → W N (F.map i))

def LeftBousfield [HasInitial C] (A L : ModelCategory C) (S : MorphismProperty C) : Prop :=
  Cof L = Cof A ∧ W A ≤ W L ∧ S ≤ W L ∧
  ∀ (D : Type 1) [Category.{0} D] (N : ModelCategory D)
    (F : C ⥤ D) (G : D ⥤ C), (F ⊣ G) → PreservesQuillenClasses A N F →
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), S f → Cof A (initial.to X) →
      Cof A (initial.to Y) → W N (F.map f)) → PreservesQuillenClasses L N F

/-- Only lifting tests outside the second structure's cofibrations are new. -/
def TestRight (A B : ModelCategory C) : MorphismProperty C :=
  fun _ _ p => Fib B p ∧ ∀ ⦃U V : C⦄ (j : U ⟶ V),
    Cof A j → W B j → ¬ Cof B j → HasLiftingProperty j p

def FactorizationTest (A B : ModelCategory C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Fib A f → ¬ W B f →
    Nonempty (MorphismProperty.MapFactorizationData (Cof A ⊓ W B) (TestRight A B) f)

theorem main : ∀ (C : Type 1) [Category.{0} C] [HasLimits C] [HasColimits C]
    (A B L : ModelCategory C), Cof B ≤ Cof A → Fib A ≤ Fib B → W A ≤ W B →
    LeftBousfield A L (W B) → (W B = W L ↔ FactorizationTest A B) := by sorry

end OMA.S_mo_150415_c2
