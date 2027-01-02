import OMAStatements.S_mo_483445_c2

open OMA.S_mo_483445_c2

private theorem split_factorization (n : ℕ) (hn : n ≠ 0) :
    C1 n * D1 n = n := by
  unfold C1 D1 Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_add, Nat.add_sub_of_le]
      rw [Nat.ceil_le]
      exact (div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).2 (by linarith [Nat.cast_nonneg (α := ℚ) (n.factorization p)])
    _ = n := Nat.factorization_prod_pow_eq_self hn

private theorem c1_power_dvd (q p : ℕ) (hp : p ∈ q.primeFactors) :
    C1 (p ^ q.factorization p) ∣ C1 q := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ha : q.factorization p ≠ 0 := by
    simpa [← Nat.support_factorization] using hp
  unfold C1
  rw [Nat.factorization_pow, hprime.factorization, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.prod_single_index (by simp)]
  exact Finset.dvd_prod_of_mem _ (by simpa [Nat.support_factorization] using hp)

theorem OMA.solution : type_of% @OMA.S_mo_483445_c2.main := by
  classical
  intro q hq χ χj hχ L hlocal x
  let m : ℕ → ℕ := fun p => p ^ q.factorization p
  let k : ℕ → ℕ := fun p => C1 q / C1 (m p)
  have hsplit : ∀ n : ℕ, 0 < n → (C1 n : ℂ) * (D1 n : ℂ) = (n : ℂ) := by
    intro n hn
    exact_mod_cast split_factorization n (Nat.ne_of_gt hn)
  have hm : ∀ p ∈ q.primeFactors, 0 < m p := by
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hc : ∀ n : ℕ, 0 < n → (C1 n : ℂ) ≠ 0 := by
    intro n hn hz
    have e := hsplit n hn
    rw [hz, zero_mul] at e
    exact (by exact_mod_cast Nat.ne_of_gt hn : (n : ℂ) ≠ 0) e.symm
  have hd : ∀ n : ℕ, 0 < n → (D1 n : ℂ) ≠ 0 := by
    intro n hn hz
    have e := hsplit n hn
    rw [hz, mul_zero] at e
    exact (by exact_mod_cast Nat.ne_of_gt hn : (n : ℂ) ≠ 0) e.symm
  have hk : ∀ p ∈ q.primeFactors, C1 (m p) * k p = C1 q := by
    intro p hp
    exact Nat.mul_div_cancel' (c1_power_dvd q p hp)
  have hkc : ∀ p ∈ q.primeFactors, (k p : ℂ) = (C1 q : ℂ) / (C1 (m p) : ℂ) := by
    intro p hp
    apply (eq_div_iff (hc _ (hm p hp))).2
    rw [mul_comm]
    exact_mod_cast hk p hp
  refine ⟨hχ _, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    have he : (C1 (m p) : ℤ) * (k p : ℤ) = (C1 q : ℤ) := by
      exact_mod_cast hk p hp
    have harg : (1 + (C1 q : ℤ) * x) = 1 + (C1 (m p) : ℤ) * ((k p : ℤ) * x) := by
      rw [← mul_assoc, he]
    change χj p (((1 + (C1 q : ℤ) * x : ℤ)) : ZMod (m p)) = _
    rw [harg, hlocal p hp]
    congr 1
    push_cast
    rw [hkc p hp]
    ring
  · apply congrArg Complex.exp
    rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))]
    apply congrArg (fun z => 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    change (L p : ℂ) * ((C1 q : ℂ) / (C1 (m p) : ℂ)) / (D1 (m p) : ℂ) =
      (C1 q : ℂ) * ((L p : ℂ) / ((p : ℂ) ^ q.factorization p))
    rw [mul_div_assoc, div_div, hsplit _ (hm p hp)]
    push_cast [m]
    ring
  · congr 1
    apply (eq_div_iff (hd q hq)).2
    rw [← hsplit q hq]
    ring
