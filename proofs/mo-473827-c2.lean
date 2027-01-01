import OMAStatements.S_mo_473827_c2
open scoped TensorProduct
namespace OMA.S_mo_473827_c2
variable (R : Type) [CommRing R] (n : ℕ)

private def diag (t : R) : F R n →ₐ[R] (B R n t ⊗[R] B R n 1) :=
  FreeAlgebra.lift R fun x =>
    q R n t (FreeAlgebra.ι R x) ⊗ₜ[R] q R n 1 (FreeAlgebra.ι R x)

private theorem respects (t : R) : ∀ ⦃x y⦄, Rel R n t x y → diag R n t x = diag R n t y := by
  intro x y h
  have ht := RingQuot.mkAlgHom_rel R h
  cases h with
  | inv i =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.inv (R := R) (n := n) (d := (1 : R)) i)
    simp only [s, map_mul, map_one] at ht hu
    simp only [diag, q, s, map_mul, map_one, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
    rfl
  | sq i =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.sq (R := R) (n := n) (d := (1 : R)) i)
    simp only [e, map_mul, map_smul, one_smul] at ht hu
    simp only [diag, q, e, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu, TensorProduct.smul_tmul']
  | se i =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.se (R := R) (n := n) (d := (1 : R)) i)
    simp only [s, e, map_mul] at ht hu
    simp only [diag, q, s, e, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | es i =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.es (R := R) (n := n) (d := (1 : R)) i)
    simp only [s, e, map_mul] at ht hu
    simp only [diag, q, s, e, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | far a b i j h =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.far (R := R) (n := n) (d := (1 : R)) a b i j h)
    simp only [map_mul] at ht hu
    simp only [diag, q, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | braid i j h =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.braid (R := R) (n := n) (d := (1 : R)) i j h)
    simp only [s, map_mul] at ht hu
    simp only [diag, q, s, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | sandwich i j h =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.sandwich (R := R) (n := n) (d := (1 : R)) i j h)
    simp only [e, map_mul] at ht hu
    simp only [diag, q, e, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | mix i j h =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.mix (R := R) (n := n) (d := (1 : R)) i j h)
    simp only [s, e, map_mul] at ht hu
    simp only [diag, q, s, e, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]
  | xim i j h =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.xim (R := R) (n := n) (d := (1 : R)) i j h)
    simp only [s, e, map_mul] at ht hu
    simp only [diag, q, s, e, map_mul, FreeAlgebra.lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, ht, hu]

private def delta (t : R) := RingQuot.liftAlgHom R ⟨diag R n t, respects R n t⟩

private def counit : B R n 1 →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (fun _ => (1 : R)), by
    intro x y h
    cases h <;> simp [s, e]⟩

private theorem delta_gen (t : R) (x : Bool × Fin (n-1)) :
    delta R n t (q R n t (FreeAlgebra.ι R x)) =
      q R n t (FreeAlgebra.ι R x) ⊗ₜ[R] q R n 1 (FreeAlgebra.ι R x) := by
  simp only [delta, q, RingQuot.liftAlgHom_mkAlgHom_apply, diag, FreeAlgebra.lift_ι_apply]

private theorem counit_gen (x : Bool × Fin (n-1)) :
    counit R n (q R n 1 (FreeAlgebra.ι R x)) = 1 := by
  simp only [counit, q, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

end OMA.S_mo_473827_c2

open OMA.S_mo_473827_c2
theorem OMA.solution : type_of% @OMA.S_mo_473827_c2.main := by
  intro R inst n
  refine ⟨delta R n, counit R n, delta_gen R n, counit_gen R n, ?_, ?_, ?_⟩
  · intro t
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    simp [delta_gen]
  · intro t
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    simp [delta_gen, counit_gen]
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext x
    simp [delta_gen, counit_gen]
