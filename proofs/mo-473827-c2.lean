import OMAStatements.S_mo_473827_c2
namespace OMA.S_mo_473827_c2
open scoped TensorProduct
variable (R : Type) [CommRing R] (n : ℕ)

private def diag (t : R) :=
  FreeAlgebra.lift R fun x => q R n t (.ι R x) ⊗ₜ[R] q R n 1 (.ι R x)

private theorem key (t : R) {x y} (h : Rel R n 1 x y) (ht : q R n t x = q R n t y) :
    diag R n t x = diag R n t y := by
  have hu := RingQuot.mkAlgHom_rel R h
  cases h <;> simp_all [diag, q, s, e] <;> rfl

private theorem respects (t : R) ⦃x y⦄ (h : Rel R n t x y) : diag R n t x = diag R n t y := by
  have ht := RingQuot.mkAlgHom_rel R h
  cases h
  case sq i =>
    have hu := RingQuot.mkAlgHom_rel R (Rel.sq (d := (1 : R)) i)
    simp_all [diag, q, e]
    rfl
  all_goals exact key R n t (by constructor <;> assumption) ht

end OMA.S_mo_473827_c2

open OMA.S_mo_473827_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_473827_c2.main := by
  intro R inst n
  refine ⟨fun t => RingQuot.liftAlgHom R ⟨diag R n t, respects R n t⟩,
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => 1, fun x y h => by cases h <;> simp [s, e]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    try ext x
    simp [diag, q]
