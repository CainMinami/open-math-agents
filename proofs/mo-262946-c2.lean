import OMAStatements.S_mo_262946_c2

open scoped TensorProduct
open KaehlerDifferential


theorem OMA.solution : type_of% @OMA.S_mo_262946_c2.main := by
  intro A B A' _ _ _ _ _
  letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := A') (B := B)
  let d := (tensorKaehlerEquiv A A' B (A' ⊗[A] B)).symm.compDer (D A' (A' ⊗[A] B))
  have hd : ∀ (a : A') (b : B), d (a ⊗ₜ[A] b) =
      algebraMap A' (A' ⊗[A] B) a ⊗ₜ[B] D A B b :=
    fun a b => tensorKaehlerEquiv_symm_D_tmul A A' B a b
  refine ⟨d, hd, ?_⟩
  intro f hf
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact (hf a b).trans (hd a b).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]
