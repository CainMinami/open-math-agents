import OMAStatements.S_mo_476982_c2
import Mathlib

namespace W14_mo_476982

open Polynomial TensorProduct

theorem finite_case (A B M : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M] :
    Subsingleton M ↔ ∀ p : PrimeSpectrum A, Subsingleton (p.asIdeal.ResidueField ⊗[A] M) := by
  have : Module.Finite A M := Module.Finite.trans B M
  rw [← Module.support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun p => ?_
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]

theorem not_flat : ¬ Module.Flat ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) := by
  intro hf
  have hreg : IsRegular (X : ℚ[X]) := IsRegular.of_ne_zero (X_ne_zero (R := ℚ))
  have hs := Module.Flat.isSMulRegular_of_isRegular (R := ℚ[X]) (M := ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) hreg
  have h1 : (X : ℚ[X]) • (1 : ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) = (X : ℚ[X]) • (0 : ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) := by
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.span {(X : ℚ[X])}) X * 1 = 0
    rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h2 : (1 : ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) = 0 := hs h1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h2
  have := Polynomial.natDegree_le_of_dvd h2 one_ne_zero
  simp at this

end W14_mo_476982

open W14_mo_476982 in
theorem OMA.solution : type_of% @OMA.S_mo_476982_c2.main := by
  refine ⟨fun A B M _ _ _ _ _ _ _ _ _ => finite_case A B M, ?_, not_flat⟩
  infer_instance
