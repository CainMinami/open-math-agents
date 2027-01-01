-- corrects: mo-140365
import Mathlib

/-!
For the comonoid A in associative algebras, use the tensor algebra T(A)
to present generators [a] subject only to scalar and addition relations.
The free algebra on two copies of A admits the word [inl a][inr b],
without imposing commutation between the copies. A pair of diagrams
asks that evaluation of these words factor through [a ⊗ b] and that
the resulting arrow send [Δa] to the scalar εa. All arrows are unital
K-algebra homomorphisms, including the unknowns.
-/

open TensorProduct
namespace OMA.S_mo_140365_c2
noncomputable section

variable (K A : Type) [Field K] [Ring A] [Bialgebra K A]

def purePairs : FreeAlgebra K (A × A) →ₐ[K] TensorAlgebra K (A ⊗[K] A) :=
  FreeAlgebra.lift K fun p => TensorAlgebra.ι K (p.1 ⊗ₜ[K] p.2)

def words : FreeAlgebra K (A × A) →ₐ[K] FreeAlgebra K (A ⊕ A) :=
  FreeAlgebra.lift K fun p =>
    FreeAlgebra.ι K (Sum.inl p.1 : A ⊕ A) * FreeAlgebra.ι K (Sum.inr p.2 : A ⊕ A)

def copair (f g : TensorAlgebra K A →ₐ[K] A) : FreeAlgebra K (A ⊕ A) →ₐ[K] A :=
  FreeAlgebra.lift K (Sum.elim (f.comp FreeAlgebra.toTensor ∘ FreeAlgebra.ι K)
    (g.comp FreeAlgebra.toTensor ∘ FreeAlgebra.ι K))

def delta : FreeAlgebra K A →ₐ[K] TensorAlgebra K (A ⊗[K] A) :=
  FreeAlgebra.lift K fun a => TensorAlgebra.ι K (Bialgebra.comulAlgHom K A a)

def evaluate : FreeAlgebra K A →ₐ[K] A := FreeAlgebra.lift K id

def triangle (f g : TensorAlgebra K A →ₐ[K] A) : Prop :=
  ∃ c : TensorAlgebra K (A ⊗[K] A) →ₐ[K] A,
    c.comp (purePairs K A) = (copair K A f g).comp (words K A) ∧
    c.comp (delta K A) =
      (Algebra.ofId K A).comp ((Bialgebra.counitAlgHom K A).comp (evaluate K A))

def diagrams : Prop :=
  ∃ i s : TensorAlgebra K A →ₐ[K] A,
    i.comp FreeAlgebra.toTensor = evaluate K A ∧
    triangle K A s i ∧ triangle K A i s

theorem main :
    ∀ (k B : Type) [Field k] [Ring B] [b : Bialgebra k B],
      diagrams k B ↔ ∃ h : HopfAlgebra k B, h.toHopfAlgebraStruct.toBialgebra = b := by
  sorry

end
end OMA.S_mo_140365_c2
