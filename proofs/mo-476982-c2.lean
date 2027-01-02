import OMAStatements.S_mo_476982_c2

open OMA.S_mo_476982_c2
open Polynomial TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_476982_c2.main := by
  constructor
  · intro A B M _ _ _ _ _ _ _ _ _
    letI : Module.Finite A M := Module.Finite.trans B M
    constructor
    · intro h p
      letI := h
      infer_instance
    · intro h
      apply (Module.support_eq_empty_iff (R := A)).mp
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (not_nontrivial_iff_subsingleton.mpr (h p))
        ((Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp)
  · let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X])}
    change Module.Finite ℚ[X] (ℚ[X] ⧸ I) ∧ ¬ Module.Flat ℚ[X] (ℚ[X] ⧸ I)
    constructor
    · infer_instance
    · intro h
      letI := h
      have hreg : IsSMulRegular (ℚ[X] ⧸ I) (X : ℚ[X]) :=
        Module.Flat.isSMulRegular_of_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero)
      have hx : (X : ℚ[X]) ∈ I := Ideal.mem_span_singleton_self _
      have he : (X : ℚ[X]) • (1 : ℚ[X] ⧸ I) = (X : ℚ[X]) • (0 : ℚ[X] ⧸ I) := by
        rw [smul_zero]
        change Ideal.Quotient.mk I ((X : ℚ[X]) * 1) = 0
        rw [mul_one]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hx
      have hmem : (1 : ℚ[X]) ∈ I :=
        (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp (hreg he)
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
      have hc := congrArg (fun p : ℚ[X] => p.eval 0) hq
      simpa only [eval_mul, eval_X, mul_zero, eval_one, zero_ne_one] using hc
