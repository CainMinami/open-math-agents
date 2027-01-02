import OMAReductions.R_oeis_a255746_R1

theorem OMA.solution : OMA.R_oeis_a255746_R1.H1 := by
  unfold OMA.R_oeis_a255746_R1.H1
  intro p q hp hq hne
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩, ?_⟩
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
