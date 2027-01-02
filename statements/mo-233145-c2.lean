-- corrects: mo-233145
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Basic

/-!
# Chevalley property for Tannakian categories

Source: https://mathoverflow.net/questions/233145
Credit: original statement @yhay81; corrected statement: @TataSatyaPratheek.

The question asks whether all Tannakian categories have the Chevalley property (that the tensor
product of every two semisimple objects is semisimple), stating that the categories `Rep_k(G)`
have the Chevalley property over a field `k` without assuming `char(k) = 0`. As noted in the
comments and the author's subsequent edit, this fails in positive characteristic even for finite
groups `G`: the tensor square of a simple finite-dimensional representation of a finite group `G`
over a field `k` need not be semisimple. The author then edited the question: "By zeno's comment,
Chevalley property is not valid even for neutral Tannakian categories in positive characteristic.
So let's add a further condition char(k)=0 to above question."

What was corrected (review issue #301632, following #301086): the previous edition `mo-233145`
quantified over all fields `k`, including the positive characteristic that the edited question
excludes. Here `main` assumes `[CharZero k]`, the condition the author added; the definitions and
the rest of `main` are unchanged.
-/

namespace OMA.S_mo_233145_c2

/-- A `k`-subspace `W` of `V` is `G`-invariant under a representation `ρ : G →* (V →ₗ[k] V)`. -/
def IsInvariant (k : Type) [Field k] (G : Type) [Group G]
    (V : Type) [AddCommGroup V] [Module k V]
    (ρ : G →* (V →ₗ[k] V)) (W : Submodule k V) : Prop :=
  ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

/-- A representation `ρ` on `V` is simple (irreducible) if `V` is nontrivial and has no proper
nonzero `G`-invariant subspaces. -/
def IsSimpleRep (k : Type) [Field k] (G : Type) [Group G]
    (V : Type) [AddCommGroup V] [Module k V]
    (ρ : G →* (V →ₗ[k] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, IsInvariant k G V ρ W → W = ⊥ ∨ W = ⊤

/-- A representation `ρ` on `V` is semisimple (completely reducible) if every `G`-invariant
subspace admits a `G`-invariant complementary subspace. -/
def IsSemisimpleRep (k : Type) [Field k] (G : Type) [Group G]
    (V : Type) [AddCommGroup V] [Module k V]
    (ρ : G →* (V →ₗ[k] V)) : Prop :=
  ∀ W : Submodule k V, IsInvariant k G V ρ W →
    ∃ U : Submodule k V, IsInvariant k G V ρ U ∧ IsCompl W U

/-- The tensor product representation of `G` on `V₁ ⊗[k] V₂`. -/
noncomputable def tensorRep (k : Type) [Field k] (G : Type) [Group G]
    (V₁ : Type) [AddCommGroup V₁] [Module k V₁]
    (V₂ : Type) [AddCommGroup V₂] [Module k V₂]
    (ρ₁ : G →* (V₁ →ₗ[k] V₁)) (ρ₂ : G →* (V₂ →ₗ[k] V₂)) :
    G →* (TensorProduct k V₁ V₂ →ₗ[k] TensorProduct k V₁ V₂) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := by simp
  map_mul' g h := by
    apply TensorProduct.ext'
    intro v₁ v₂
    simp

theorem main :
    ∀ (k : Type) [Field k] [CharZero k]
      (G : Type) [Group G] [Fintype G]
      (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (ρ : G →* (V →ₗ[k] V)),
      IsSimpleRep k G V ρ →
      IsSemisimpleRep k G (TensorProduct k V V) (tensorRep k G V V ρ ρ) := by
  sorry

end OMA.S_mo_233145_c2
