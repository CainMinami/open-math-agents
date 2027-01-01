-- corrects: mo-330447
import Mathlib

/-!
For the module version of https://mathoverflow.net/questions/330447,
pick independently a nonzero submodule of each nonzero cyclic quotient
of the regular left module. Add any extra modules, with no closure or
coverage conditions. Taking all images of these generators and summing
gives exactly the requested preradicals as the parameters vary.
The construction even works without Noetherianity.
-/
namespace OMA.S_mo_330447_c2

abbrev Assignment (R : Type) [Ring R] := (M : ModuleCat.{0} R) → Submodule R M

variable {R : Type} [Ring R]

def Good (τ : Assignment R) : Prop :=
  (∀ {M N : ModuleCat.{0} R} (f : M →ₗ[R] N), Submodule.map f (τ M) ≤ τ N) ∧
  (∀ M, τ (ModuleCat.of R (τ M)) = ⊤) ∧
  (∀ M : ModuleCat.{0} R, Nontrivial M → τ M ≠ ⊥)

abbrev CyclicIndex (R : Type) [Ring R] :=
  {I : Submodule R R // Nontrivial (R ⧸ I)}

abbrev Choices (R : Type) [Ring R] :=
  (i : CyclicIndex R) → {S : Submodule R (R ⧸ i.val) // S ≠ ⊥}

def Generators (s : Choices R) (P : Set (ModuleCat.{0} R)) : Set (ModuleCat.{0} R) :=
  P ∪ Set.range (fun i => ModuleCat.of R (s i).val)

def Trace (G : Set (ModuleCat.{0} R)) : Assignment R :=
  fun M => ⨆ A : G, ⨆ f : A.val →ₗ[R] M, LinearMap.range f

theorem main :
    ∀ (R : Type) [Ring R] (τ : Assignment R), Good τ ↔
      ∃ (s : Choices R) (P : Set (ModuleCat.{0} R)), τ = Trace (Generators s P) := by
  sorry

end OMA.S_mo_330447_c2
