import OMAStatements.S_mo_204401_c2
import Mathlib

namespace W4_204401

lemma adjoin_le {F : Type} [Field F] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) F))
    (V : Submodule F (Matrix (Fin n) (Fin n) F)) (h1 : (1 : Matrix (Fin n) (Fin n) F) ∈ V)
    (hS : ∀ a ∈ S, ∀ v ∈ V, a * v ∈ V) :
    Subalgebra.toSubmodule (Algebra.adjoin F S) ≤ V := by
  intro x hx
  have key : ∀ v ∈ V, x * v ∈ V := by
    induction hx using Algebra.adjoin_induction with
    | mem a ha => exact hS a ha
    | algebraMap r =>
      intro v hv
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact V.smul_mem r hv
    | add a b _ _ iha ihb =>
      intro v hv
      rw [add_mul]
      exact V.add_mem (iha v hv) (ihb v hv)
    | mul a b _ _ iha ihb =>
      intro v hv
      rw [mul_assoc]
      exact iha _ (ihb v hv)
  have := key 1 h1
  rwa [mul_one] at this

lemma adjoin_mem {F : Type} [Field F] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) F)) :
    (1 : Matrix (Fin n) (Fin n) F) ∈ Subalgebra.toSubmodule (Algebra.adjoin F S) ∧
      ∀ a ∈ S, ∀ v ∈ Subalgebra.toSubmodule (Algebra.adjoin F S),
        a * v ∈ Subalgebra.toSubmodule (Algebra.adjoin F S) := by
  refine ⟨(Algebra.adjoin F S).one_mem, ?_⟩
  intro a ha v hv
  exact (Algebra.adjoin F S).mul_mem (Algebra.subset_adjoin ha) hv

end W4_204401

theorem OMA.solution : type_of% @OMA.S_mo_204401_c2.main := by
  intro F _ n S T
  refine ⟨⟨W4_204401.adjoin_mem S, ?_⟩, ?_⟩
  · intro V hV
    exact W4_204401.adjoin_le S V hV.1 hV.2
  · ext x
    simp [Subalgebra.mem_toSubmodule]
