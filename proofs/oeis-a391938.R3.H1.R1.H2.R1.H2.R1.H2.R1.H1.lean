import OMAReductions.R_oeis_a391938_R3_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Credit: @vavo (parity and the estimate using arithDeriv, also digit_pos and log_lb)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412122
-- Source: proofs/oeis-a391938.R3.H1.R1.H2.R1.H2.R1.H1.lean
-- Earlier source cited there: proofs/oeis-a391938.R3.H1.R1.H1.lean (blob 9e2510707b).
-- Source: reductions/oeis-a391938.R3.lean

open OMA.S_oeis_a391938 Nat Finset

-- 3, 5, 7, 11, 13の部分集合で積が区間に入ると、重みの和は4の倍数になる
private theorem small_support :
    ∀ s ∈ ((Finset.Icc 3 13).filter Nat.Prime).powerset,
      1200 < ∏ p ∈ s, p → (∏ p ∈ s, p) ≤ 2400 → 4 ∣ ∑ p ∈ s, primorial (p - 1) := by
  decide +kernel

private lemma even_log {k : ℕ} (h : ∀ p ∈ k.primeFactors, 3 ≤ p) :
    2 ∣ primorialLog k := by
  unfold primorialLog
  refine Finset.dvd_sum fun p hp => dvd_mul_of_dvd_right ?_ _
  unfold primorial
  have := h p hp
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)

private lemma deriv_bound {b : ℕ} (h : 2 ∣ b) : b ≤ 2 * arithDeriv b := by
  by_cases hb : b = 0
  · simp [hb]
  have hmem : 2 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hb⟩
  have hhalf : b / 2 ≤ arithDeriv b := by
    unfold arithDeriv
    exact le_trans (Nat.le_mul_of_pos_left _ (OMA.R_oeis_a391938_R3.digit_pos hmem))
      (Finset.single_le_sum (f := fun p => b.factorization p * (b / p))
        (fun _ _ => Nat.zero_le _) hmem)
  omega

theorem OMA.solution : OMA.R_oeis_a391938_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k b q r hlo hhi _hnopp h2k hsf hsfpl hq hr hqr hlt hpl heq
  have hodd : ∀ p ∈ k.primeFactors, 3 ≤ p := by
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have : p ≠ 2 := by
      intro he
      exact h2k (he ▸ Nat.dvd_of_mem_primeFactors hp)
    omega
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr (show 1 < k by omega)
  have hq3 : 3 < q := lt_of_le_of_lt (hodd p₀ hp₀) (hlt p₀ hp₀)
  have h2b : 2 ∣ b := by
    have htwo := even_log hodd
    rw [hpl] at htwo
    rcases Nat.prime_two.dvd_mul.mp htwo with h | h
    · exact h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
      omega
  have upper : primorialLog k + 2 * (b * (q + r)) ≤ 2 * k := by
    rw [hpl, heq]
    nlinarith [Nat.mul_le_mul_right (q * r) (deriv_bound h2b)]
  have hsub : k.primeFactors ⊆ (Finset.Icc 3 13).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hodd p hp, ?_⟩,
      Nat.prime_of_mem_primeFactors hp⟩
    by_contra hlarge
    have hmin : 30030 ≤ primorialLog k := calc
      30030 = primorial 13 := by decide
      _ ≤ primorial (p - 1) := primorial_mono (by omega)
      _ ≤ primorialLog k := OMA.R_oeis_a391938_R3.log_lb hp
    omega
  have hfour := small_support k.primeFactors (Finset.mem_powerset.mpr hsub)
  rw [Nat.prod_primeFactors_of_squarefree hsf] at hfour
  have hlog : primorialLog k = ∑ p ∈ k.primeFactors, primorial (p - 1) := by
    unfold primorialLog
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), one_mul]
  rw [hlog] at hsfpl
  exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsfpl 2 (hfour hlo hhi)))
