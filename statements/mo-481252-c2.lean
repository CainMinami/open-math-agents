-- corrects: mo-481252
import Mathlib

/-!
# Dense image for morphisms of Grothendieck sites
https://mathoverflow.net/questions/481252

For a morphism (D,K) → (C,J) presented by a continuous functor F in the
opposite direction, take density in the sense of geometric morphisms of
toposes (Bunge and Funk, Singular Coverings of Toposes, §2.2, over Set).
The direct image must preserve the initial sheaf. Equivalently the inverse
image detects initiality. Both admit the following test on site objects:
an object not covered by the empty sieve stays so after base change.
On the small étale site the empty family covers precisely the empty objects.
-/

namespace OMA.S_mo_481252_c2

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {C D : Type} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous J K]
    (L : Sheaf J (Type 0) ⥤ Sheaf K (Type 0)) [PreservesFiniteLimits L],
    (L ⊣ F.sheafPushforwardContinuous (Type 0) J K) →
    ((∀ U : C, ⊥ ∈ K (F.obj U) → ⊥ ∈ J U) ↔
      (∀ B : Sheaf K (Type 0), Nonempty (IsInitial B) →
        Nonempty (IsInitial ((F.sheafPushforwardContinuous (Type 0) J K).obj B)))) ∧
    ((∀ U : C, ⊥ ∈ K (F.obj U) → ⊥ ∈ J U) ↔
      (∀ A : Sheaf J (Type 0), Nonempty (IsInitial (L.obj A)) →
        Nonempty (IsInitial A))) := by sorry

end OMA.S_mo_481252_c2
