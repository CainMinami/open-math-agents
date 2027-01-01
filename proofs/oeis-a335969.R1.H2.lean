import OMAReductions.R_oeis_a335969_R1

theorem OMA.solution : OMA.R_oeis_a335969_R1.H2 := by
  unfold OMA.R_oeis_a335969_R1.H2
  intro z hz hp
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have e : 77 * z = 7 * 11 * z := by ring
  rw [e]
  have c1 : Nat.Coprime 7 11 := by norm_num
  have c2 : Nat.Coprime (7 * 11) z :=
    Nat.Coprime.mul_left ((Nat.coprime_primes h7 hp).mpr (by omega)) ((Nat.coprime_primes h11 hp).mpr (by omega))
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨c2, Nat.squarefree_mul_iff.mpr ⟨c1, h7.squarefree, h11.squarefree⟩, hp.squarefree⟩, ?_⟩
  rw [Nat.primeFactors_mul (by norm_num) hp.ne_zero, Nat.primeFactors_mul (by norm_num) (by norm_num),
    h7.primeFactors, h11.primeFactors, hp.primeFactors]
  rw [Finset.card_union_of_disjoint (by simp; omega), Finset.card_union_of_disjoint (by simp)]
  simp
