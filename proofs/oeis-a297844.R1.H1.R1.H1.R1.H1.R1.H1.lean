import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Completing each prime exponent of `A` to the next multiple of five:
if `A * B` is a fifth power and `D` is the completion factor, then
`A * D` is a fifth power and `B = D * t ^ 5`.  Both parts are checked
prime by prime through `Nat.factorization`. -/
theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1.H1
  intro A B r hA hB h
  set D := ∏ p ∈ A.primeFactors, p ^ ((5 - A.factorization p % 5) % 5) with hD
  have hD_ne : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hDfac : ∀ q : ℕ, D.factorization q = (5 - A.factorization q % 5) % 5 := by
    intro q
    by_cases hq : q.Prime
    · rw [hD, Nat.factorization_prod_apply
        (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      have hsum : (∑ p ∈ A.primeFactors,
            (p ^ ((5 - A.factorization p % 5) % 5)).factorization q)
          = ∑ p ∈ A.primeFactors,
            if p = q then (5 - A.factorization p % 5) % 5 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp)]
        simp [Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq' A.primeFactors q
        (fun p => (5 - A.factorization p % 5) % 5)]
      by_cases hmem : q ∈ A.primeFactors
      · simp [hmem]
      · have h0 : A.factorization q = 0 := by
          rw [← Nat.support_factorization] at hmem
          exact Finsupp.notMem_support_iff.mp hmem
        simp [hmem, h0]
    · have h1 : D.factorization q = 0 :=
        (Nat.factorization_eq_zero_iff D q).mpr (Or.inl hq)
      have h2 : A.factorization q = 0 :=
        (Nat.factorization_eq_zero_iff A q).mpr (Or.inl hq)
      simp [h1, h2]
  have harith : ∀ q : ℕ, 5 ∣ A.factorization q + (5 - A.factorization q % 5) % 5 ∧
      (5 - A.factorization q % 5) % 5 ≤ B.factorization q ∧
      5 ∣ B.factorization q - (5 - A.factorization q % 5) % 5 := by
    intro q
    have hsum : A.factorization q + B.factorization q = 5 * r.factorization q := by
      have := congrFun (congrArg DFunLike.coe
        (show (A * B).factorization = (r ^ 5).factorization by rw [h])) q
      rwa [Nat.factorization_mul hA hB, Nat.factorization_pow] at this
      -- this : (A.factorization + B.factorization) q = (5 • r.factorization) q
    omega
  constructor
  · -- A * D is a fifth power
    set f := (A * D).factorization.mapRange (· / 5) (by simp) with hf
    refine ⟨f.prod (· ^ ·), ?_⟩
    apply Nat.eq_of_factorization_eq (mul_ne_zero hA hD_ne)
    · apply pow_ne_zero
      apply Finsupp.prod_ne_zero_iff.mpr
      intro p hp
      have hp' : p ∈ (A * D).primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.support_mapRange hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero
    · intro q
      have hsfac : (f.prod (· ^ ·)).factorization = f := by
        apply Nat.prod_pow_factorization_eq_self
        intro p hp
        have hp' : p ∈ (A * D).primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.support_mapRange hp
        exact Nat.prime_of_mem_primeFactors hp'
      rw [Nat.factorization_pow, hsfac]
      have hdvd : 5 ∣ (A * D).factorization q := by
        rw [Nat.factorization_mul hA hD_ne]
        simp only [Finsupp.add_apply, hDfac q]
        exact (harith q).1
      simp [hf, Finsupp.mapRange_apply, Nat.mul_div_cancel' hdvd]
  · -- B = D * t^5
    set t := ∏ p ∈ B.primeFactors,
      p ^ ((B.factorization p - D.factorization p) / 5) with ht
    refine ⟨t, ?_⟩
    have ht_ne : t ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have htfac : ∀ q : ℕ, t.factorization q =
        (B.factorization q - D.factorization q) / 5 := by
      intro q
      by_cases hq : q.Prime
      · rw [ht, Nat.factorization_prod_apply
          (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
        have hsum : (∑ p ∈ B.primeFactors,
              (p ^ ((B.factorization p - D.factorization p) / 5)).factorization q)
            = ∑ p ∈ B.primeFactors,
              if p = q then (B.factorization p - D.factorization p) / 5 else 0 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp)]
          simp [Finsupp.single_apply]
        rw [hsum, Finset.sum_ite_eq' B.primeFactors q
          (fun p => (B.factorization p - D.factorization p) / 5)]
        by_cases hmem : q ∈ B.primeFactors
        · simp [hmem]
        · have h0 : B.factorization q = 0 := by
            rw [← Nat.support_factorization] at hmem
            exact Finsupp.notMem_support_iff.mp hmem
          have hd0 : D.factorization q = 0 := by
            rw [hDfac q]
            have := (harith q).2.1
            omega
          simp [hmem, h0, hd0]
      · have h1 : t.factorization q = 0 :=
          (Nat.factorization_eq_zero_iff t q).mpr (Or.inl hq)
        have h2 : B.factorization q = 0 :=
          (Nat.factorization_eq_zero_iff B q).mpr (Or.inl hq)
        have h3 : D.factorization q = 0 :=
          (Nat.factorization_eq_zero_iff D q).mpr (Or.inl hq)
        simp [h1, h2, h3]
    apply Nat.eq_of_factorization_eq hB (mul_ne_zero hD_ne (pow_ne_zero 5 ht_ne))
    intro q
    rw [Nat.factorization_mul hD_ne (pow_ne_zero 5 ht_ne), Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, htfac q, smul_eq_mul]
    have hle := (harith q).2.1
    have hdvd := (harith q).2.2
    rw [hDfac q]
    omega
