import FormalConjectures.Wikipedia.AgohGiuga

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @TheWaler, earlier shorter proof: @vailKAKO)

/-!
Shorter proof of `AgohGiuga.isStrongGiuga_iff`.

If `n` is a strong Giuga number, the sum `T` of `x ^ (n - 1)` over `ZMod n` is `-1`. Multiplying the
variable by a unit `b` gives `b ^ (n - 1) * T = T`, so `b ^ (n - 1) = 1` and `n` is a Carmichael number.
No power sums over `ZMod p` are needed. For a Carmichael number, Korselt's criterion and Fermat's little
theorem give `n ∣ ∑ i ^ (n - 1) + ∑ n / p`, one prime at a time. Counting the multiples of `p` up to `n`
for this step, and the last step, follow the accepted proof of `isWeakGiuga_iff_sum_primeFactors`
by @whomewhat.
-/

open Nat Finset ZMod AgohGiuga

theorem OMA.solution : type_of% @AgohGiuga.isStrongGiuga_iff := by
  intro n hn
  have h2 := zero_lt_one.trans hn.1
  have h3 := (Nat.sub_pos_of_lt hn.1).ne'
  have := NeZero.mk h2.ne'
  have h0 : (n : ℚ) ≠ 0 := by positivity
  let S := ∑ p ∈ n.primeFactors, n / p
  have hS : ∑ p ∈ n.primeFactors, (1 / p : ℚ) = S / n := by
    rw [cast_sum, sum_div]
    exact sum_congr rfl fun p h => by rw [cast_div_charZero (dvd_of_mem_primeFactors h)]; field_simp
  simp_rw [IsStrongGiuga, and_iff_right hn, ← natCast_eq_zero_iff, hS, ← sub_div, div_eq_iff h0, sub_eq_iff_eq_add]
  norm_cast
  refine (and_iff_right_of_imp fun h b hb c => ⟨?_, hn.2, hn.1⟩).symm.trans (and_congr_right fun c => ?_)
  · have ⟨s, d⟩ := (korselts_criterion n hn).1 c
    have k : n ∣ ∑ i ∈ Ioo 0 n, i ^ (n - 1) + S := (prod_primeFactors_of_squarefree s).symm.dvd.trans <|
      prod_primes_dvd _ (fun p hp => (prime_of_mem_primeFactors hp).prime) fun p hp => by
        have ⟨P, D, _⟩ := mem_primeFactors.1 hp
        have := Fact.mk P
        have hT := sum_congr (rfl : Ioc 0 n = _) fun i _ =>
          show (i : ZMod p) ^ (n - 1) + (if p ∣ i then 1 else 0) = 1 by
            split_ifs with h
            · simp [(natCast_eq_zero_iff _ _).2 h, h3]
            · obtain ⟨c, hc⟩ := d p P D
              simp [hc, pow_mul, pow_card_sub_one_eq_one (mt (natCast_eq_zero_iff _ _).1 h)]
        rw [sum_add_distrib, ← sum_Ioo_add_eq_sum_Ioc h2] at hT
        dsimp [S]
        rw [← add_sum_erase _ _ hp, ← add_assoc]
        refine dvd_add ?_ (dvd_sum fun q hq => ?_)
        · rw [← natCast_eq_zero_iff]
          simpa [Ioc_filter_dvd_card_eq_div, (natCast_eq_zero_iff _ _).2 D, h3] using hT
        · simp_all [dvd_div_iff_mul_dvd, Coprime.mul_dvd_of_dvd_of_dvd, coprime_primes]
    rw [← natCast_eq_zero_iff] at k
    push_cast at k ⊢
    refine ⟨fun h => ⟨S / n, ?_⟩, fun ⟨m, e⟩ => by simp [e] at k; linear_combination k⟩
    rw [← mod_eq_of_lt hn.1, ← (natCast_eq_natCast_iff S 1 _).1 (by push_cast; linear_combination k - h), div_add_mod']
  · have t : ∑ x : ZMod n, x ^ (n - 1) = ∑ i ∈ range n, (i : ZMod n) ^ (n - 1) := by
      obtain _ | m := n
      · cases h2
      · exact (sum_congr rfl fun x _ => congrArg (· ^ _) (natCast_zmod_val x).symm).trans (Fin.sum_univ_eq_sum_range (fun i => (i : ZMod (m + 1)) ^ _) _)
    rw [range_eq_Ico, ← sum_Ioo_add_eq_sum_Ico h2] at t
    have e := (unitOfCoprime b c.symm).mulLeft.sum_comp univ (· ^ (n - 1)) (by simp)
    push_cast at h
    simp [mul_pow, ← mul_sum, t, h3, eq_neg_of_add_eq_zero_right h] at e
    exact (natCast_eq_zero_iff _ _).1 (by simp [Nat.cast_sub (Nat.one_le_pow _ _ hb), e])
