import OMAStatements.S_oeis_a056793_c2

open OMA.S_oeis_a056793_c2 Finset

private theorem bound {n m : ℕ} (hn : 1 ≤ n) :
    m ∈ (Nat.lcmUpto n).divisors ↔ 1 ≤ m ∧ maxPrimePower m ≤ n := by
  have h := Nat.lcmUpto_ne_zero n
  by_cases hm : m = 0
  · simp [hm, h]
  rw [Nat.mem_divisors, and_iff_left h, ← Nat.factorization_prime_le_iff_dvd hm h,
      and_iff_right (Nat.one_le_iff_ne_zero.mpr hm), maxPrimePower, max_le_iff,
      and_iff_right hn, Finset.sup_le_iff]
  constructor
  · intro H p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have t := H p pr
    rw [Nat.factorization_lcmUpto n pr] at t
    exact Nat.pow_le_of_le_log (by omega) t
  · intro H p hp
    rw [Nat.factorization_lcmUpto n hp]
    by_cases hd : p ∣ m
    · exact Nat.le_log_of_pow_le hp.one_lt (H p (hp.mem_primeFactors hd hm))
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

private theorem sums (n : ℕ) (hn : 1 ≤ n) :
    a056793 n = ∑ k ∈ Icc 1 n, a101207 k := by
  have maps : Set.MapsTo maxPrimePower (↑(Nat.lcmUpto n).divisors : Set ℕ) (Icc 1 n) :=
    fun m hm => mem_Icc.mpr ⟨le_max_left _ _, ((bound hn).mp hm).2⟩
  rw [a056793, card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun k hk => ?_
  rw [a101207, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  simp only [mem_filter, bound hn]
  have := (mem_Icc.mp hk).2
  omega

private theorem productCount (n N : ℕ) (h : n ≤ N) :
    a056793 n = ∏ q ∈ Nat.primesLE N, (Nat.log q n + 1) := by
  rw [a056793, Nat.card_divisors (Nat.lcmUpto_ne_zero n), Nat.primeFactors_lcmUpto]
  trans ∏ q ∈ Nat.primesLE n, (Nat.log q n + 1)
  · exact prod_congr rfl fun q hq => by
      rw [Nat.factorization_lcmUpto n (Nat.mem_primesLE.mp hq).2]
  apply prod_subset
  · exact fun q hq => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hq).1.trans h, (Nat.mem_primesLE.mp hq).2⟩
  intro q hq hx
  have lt : n < q := lt_of_not_ge fun le =>
    hx (Nat.mem_primesLE.mpr ⟨le, (Nat.mem_primesLE.mp hq).2⟩)
  simp [Nat.log_of_lt lt]

theorem OMA.solution : type_of% @OMA.S_oeis_a056793_c2.main := by
  refine ⟨sums, ?_⟩
  intro p e hp he
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have big : 1 < p ^ (d + 1) := one_lt_pow₀ hp.one_lt (by omega)
  generalize hu : p ^ (d + 1) = u at *
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  change p ^ (d + 1) = n + 1 at hu
  have mem : p ∈ Nat.primesLE (n + 1) := Nat.mem_primesLE.mpr
    ⟨hu ▸ Nat.le_self_pow (by omega : d + 1 ≠ 0) p, hp⟩
  have step : a056793 (n+1) = a056793 n + a101207 (n+1) := by
    rw [sums _ (by omega), sums n (by omega), Finset.sum_Icc_succ_top (by omega)]
  have prev : Nat.log p n = d := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have : p ^ d < p ^ (d+1) := pow_lt_pow_right₀ hp.one_lt (by omega)
      omega
    · omega
  have now : Nat.log p (n+1) = d+1 := hu ▸ Nat.log_pow hp.one_lt (d+1)
  have rest : (∏ q ∈ (Nat.primesLE (n+1)).erase p, (Nat.log q n + 1)) =
      ∏ q ∈ (Nat.primesLE (n+1)).erase p, (Nat.log q (n+1) + 1) := by
    refine prod_congr rfl fun q hq => ?_
    obtain ⟨ne, hq⟩ := mem_erase.mp hq
    have pr := (Nat.mem_primesLE.mp hq).2
    congr 1
    apply (Nat.log_eq_log_succ_iff pr.one_lt (by omega : n ≠ 0)).mpr
    intro eq
    exact ne (pr.dvd_of_dvd_pow (hu.symm ▸ (eq ▸ dvd_pow_self q
      (show Nat.log q (n+1) ≠ 0 by intro hz; rw [hz, pow_zero] at eq; omega)) : q ∣ p ^ (d+1))
      |> (Nat.prime_dvd_prime_iff_eq pr hp).mp)
  rw [productCount _ _ (le_refl (n+1)), productCount n (n+1) (by omega),
      ← mul_prod_erase _ _ mem, ← mul_prod_erase _ (fun q => Nat.log q n + 1) mem,
      rest, prev, now, Nat.add_mul (d+1) 1, one_mul] at step
  exact (Nat.add_left_cancel step).symm
