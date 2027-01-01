-- corrects: mo-224190
import Mathlib

namespace OMA.S_mo_224190_c2

abbrev genA : FreeGroup Bool := FreeGroup.of false
abbrev genB : FreeGroup Bool := FreeGroup.of true

def braidRels : Set (FreeGroup Bool) := {genA ^ 2 * (genB ^ 3)⁻¹}
def modRels : Set (FreeGroup Bool) := {genA ^ 2, genB ^ 3}

abbrev Braid3 := PresentedGroup braidRels
abbrev Modular := PresentedGroup modRels

abbrev a : Braid3 := PresentedGroup.of false
abbrev b : Braid3 := PresentedGroup.of true
abbrev s : Modular := PresentedGroup.of false
abbrev t : Modular := PresentedGroup.of true

def project : Braid3 →* Modular :=
  PresentedGroup.toGroup (f := fun k : Bool => if k then t else s) (by
    intro r hr
    have er : r = genA ^ 2 * (genB ^ 3)⁻¹ := Set.mem_singleton_iff.mp hr
    subst r
    have hA : s ^ 2 = 1 := by
      change (PresentedGroup.mk modRels genA) ^ 2 = 1
      rw [← map_pow (PresentedGroup.mk modRels) genA 2]
      exact PresentedGroup.one_of_mem (by simp [modRels])
    have hB : t ^ 3 = 1 := by
      change (PresentedGroup.mk modRels genB) ^ 3 = 1
      rw [← map_pow (PresentedGroup.mk modRels) genB 3]
      exact PresentedGroup.one_of_mem (by simp [modRels])
    simp [hA, hB])

def CentralKernel {E : Type*} [Group E] (q : E →* Modular) : Prop :=
  ∀ z, q z = 1 → ∀ x, Commute z x

abbrev z : Braid3 := a ^ 2

/-! The image of the central generator specifies the coefficient map from ℤ.
For each extension the possible images form exactly one coset of sixth powers.
For integral coefficients this gives the generator criterion modulo six. -/
theorem main :
    Function.Surjective project ∧ CentralKernel project ∧
    project.ker = Subgroup.zpowers z ∧ Function.Injective (fun n : ℤ => z ^ n) ∧
    (∀ (E : Type) [Group E] (q : E →* Modular),
      Function.Surjective q → CentralKernel q →
      ∃ f : Braid3 →* E, q.comp f = project ∧
        ∀ u : E, (∃ g : Braid3 →* E, q.comp g = project ∧ g z = u) ↔
          ∃ c : E, q c = 1 ∧ u = c ^ 6 * f z) ∧
    ¬ ∃ (U : Type) (inst : Group U) (p : U →* Modular),
      Function.Surjective p ∧ CentralKernel p ∧
      ∀ (E : Type) [Group E] (q : E →* Modular),
        Function.Surjective q → CentralKernel q → ∃! f : U →* E, q.comp f = p := by
  sorry

end OMA.S_mo_224190_c2
