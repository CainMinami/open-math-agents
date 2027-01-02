-- corrects: mo-483283
import Mathlib

/-!
https://mathoverflow.net/questions/483283

We give the algebraic tensor-power version, over the
constant sheaf of complex numbers. We use presentations by germs throughout.

A space of generators E with null subspaces N x presents the sheaf whose
sections on U are families in E / N x locally represented by a single member
of E. Restrictions are restrictions of families. The local persistence of
nullity in the conclusion ensures that these quotients are the actual stalks.
Local L² germs have global MemLp representatives by extension by zero from
a smaller open neighbourhood. We quotient by a.e. equality there.
Tensor products of sheaves are computed on stalks. The zeroth tensor power
is the constant sheaf (sections are locally constant), and the first uses
the canonical identification V ⊗ ℂ ≃ V.

Acyclicity is expressed by the Godement resolution. For F presented by (E,N),
the sheaf of discontinuous sections C⁰F has global representatives X → E,
taken modulo pointwise null germs. The quotient QF = C⁰F / F kills exactly
those representatives that locally come from E. In degree k+1, vanishing
of cohomology means every global section of Q^(k+1) F lifts to a global
discontinuous section of Q^k F. We express this surjectivity on representatives.
-/

namespace OMA.S_mo_483283_c2

noncomputable section
open MeasureTheory Filter Topology TensorProduct

variable {X : Type} [TopologicalSpace X]

def godementNull {E : Type} [AddCommGroup E] [Module ℂ E]
    (N : X → Submodule ℂ E) (x : X) : Submodule ℂ (X → E) where
  carrier := {f | ∃ b : E, ∀ᶠ y in 𝓝 x, f y - b ∈ N y}
  zero_mem' := ⟨0, Eventually.of_forall fun y => by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with y hy hz
    rw [Pi.add_apply, add_sub_add_comm]
    exact (N y).add_mem hy hz
  smul_mem' := by
    rintro c f ⟨a, ha⟩
    refine ⟨c • a, ?_⟩
    filter_upwards [ha] with y hy
    rw [Pi.smul_apply, ← smul_sub]
    exact (N y).smul_mem c hy

def globalLift {E : Type} [AddCommGroup E] [Module ℂ E]
    (N : X → Submodule ℂ E) : Prop :=
  ∀ f : X → E, (∀ x, ∃ b : E, ∀ᶠ y in 𝓝 x, f y - b ∈ N y) →
    ∃ b : E, ∀ x, f x - b ∈ N x

def vanishing : ℕ → {E : Type} → [AddCommGroup E] → [Module ℂ E] →
    (X → Submodule ℂ E) → Prop
  | 0, _, _, _, N => globalLift (godementNull N)
  | k + 1, _, _, _, N => vanishing k (godementNull N)

abbrev Vec := ModuleCat.{0} ℂ

abbrev tensors (V : Vec) (n : ℕ) : Vec :=
  Nat.rec (motive := fun _ => Vec) (ModuleCat.of ℂ ℂ)
    (fun _ A => ModuleCat.of ℂ (V ⊗[ℂ] A)) n

def onTensors {V W : Vec} (p : V →ₗ[ℂ] W) :
    ∀ n, tensors V n →ₗ[ℂ] tensors W n
  | 0 => LinearMap.id (R := ℂ) (M := ℂ)
  | n + 1 => TensorProduct.map p (onTensors p n)

variable [MeasurableSpace X] (μ : Measure X)

def representatives : Submodule ℂ (X → ℂ) where
  carrier := {f | MemLp f 2 μ}
  zero_mem' := MemLp.zero
  add_mem' := fun hf hg => MemLp.add hf hg
  smul_mem' := fun c _ hf => MemLp.const_smul hf c

abbrev functions := ModuleCat.of ℂ (representatives μ)

def localNull (x : X) : Submodule ℂ (functions μ) where
  carrier := {f | ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → f.val y = 0}
  zero_mem' := ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨U, hU, hf⟩ ⟨V, hV, hg⟩
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    filter_upwards [hf, hg] with y hy hz h
    change f.val y + g.val y = 0
    rw [hy h.1, hz h.2, add_zero]
  smul_mem' := by
    rintro c f ⟨U, hU, hf⟩
    refine ⟨U, hU, ?_⟩
    filter_upwards [hf] with y hy h
    change c • f.val y = 0
    rw [hy h, smul_zero]

abbrev stalk (x : X) := ModuleCat.of ℂ ((functions μ) ⧸ localNull μ x)

def germ (x : X) : functions μ →ₗ[ℂ] stalk μ x := (localNull μ x).mkQ

def nullAt (n : ℕ) (x : X) : Submodule ℂ (tensors (functions μ) n) :=
  LinearMap.ker (onTensors (V := functions μ) (W := stalk μ x) (germ μ x) n)

variable [IsFiniteMeasure μ]

def unitSection : functions μ := ⟨fun _ => 1, memLp_const (1 : ℂ)⟩

/-- The given inclusion of constants, written with the right unit factor. -/
def augmentation : tensors (functions μ) 0 →ₗ[ℂ] tensors (functions μ) 1 :=
  TensorProduct.mk ℂ (functions μ) ℂ (unitSection μ)

/-- The differential descends to germs, is exact there, and every positive
tensor power is acyclic in all strictly positive cohomological degrees. -/
theorem main :
    ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
      [ν.IsOpenPosMeasure] [ν.Regular],
    ∃ d : ∀ n : ℕ, tensors (functions ν) n →ₗ[ℂ] tensors (functions ν) (n + 1),
      d 0 = augmentation ν ∧
      (∀ n x a, a ∈ nullAt ν n x → ∀ᶠ y in 𝓝 x, a ∈ nullAt ν n y) ∧
      (∀ n x a, a ∈ nullAt ν n x → d n a ∈ nullAt ν (n + 1) x) ∧
      (∀ x a, d 0 a ∈ nullAt ν 1 x → a = 0) ∧
      (∀ n x a, d (n + 1) a ∈ nullAt ν (n + 2) x ↔
        ∃ b, a - d n b ∈ nullAt ν (n + 1) x) ∧
      (∀ n k : ℕ, vanishing k (nullAt ν (n + 1))) := by sorry

end
end OMA.S_mo_483283_c2
