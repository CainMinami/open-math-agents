import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

private lemma expand_product {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    (∏ p ∈ S, p ^ n.factorization p) = n := by
  have he : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  refine Eq.trans (Finset.prod_subset h ?_).symm he
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  rw [hz,pow_zero]

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B r ha hb he
  let S := A.primeFactors ∪ B.primeFactors
  let D := ∏ p ∈ A.primeFactors, p ^ ((5-A.factorization p%5)%5)
  have hd : D = ∏ p ∈ S, p ^ ((5-A.factorization p%5)%5) := by
    apply Finset.prod_subset (Finset.subset_union_left)
    intro p _ hp
    have hz : A.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]
  have hf (p : ℕ) : A.factorization p + B.factorization p = 5 * r.factorization p := by
    have h := congrArg (fun n : ℕ => n.factorization p) he
    simpa only [Nat.factorization_mul ha hb, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hA := expand_product ha S Finset.subset_union_left
  have hB := expand_product hb S Finset.subset_union_right
  constructor
  · refine ⟨∏ p ∈ S, p ^ ((A.factorization p+4)/5),?_⟩
    change A*D = _
    rw [hd, ← Finset.prod_pow]
    conv_lhs => lhs; rw [← hA]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  · refine ⟨∏ p ∈ S, p ^ (B.factorization p/5),?_⟩
    change B = D*_
    rw [hd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine hB.symm.trans (Finset.prod_congr rfl ?_)
    intro p _
    rw [← pow_mul,← pow_add]
    congr 1
    have := hf p
    omega
