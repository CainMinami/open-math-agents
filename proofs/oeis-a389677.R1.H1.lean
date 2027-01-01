import OMAReductions.R_oeis_a389677_R1

-- Step oeis-a389677.R1.H1: hypothesis H1 of reduction oeis-a389677.R1
-- Credit: @huurou
-- H1 := ∃ᶠ n in atTop, (2 : ℤ) ≤ a n

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426519
-- Credit: @MonMothma1ABY for level_two and its supporting lemmas, adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/4afd74300765e5b180d3b97fe3226a83c7cd8238/reductions/oeis-a389677.R2.lean
-- The supporting line argument goes back to C. Pomerance, The prime number
-- graph, Math. Comp. 33 (1979), 399–408. Thanks to @hafidh561 for suggesting
-- minimizers of p(k) − d k. No hypotheses of the second reduction are used.

namespace OMA.Proofs.A389677LevelTwo

open Filter Finset
open OMA.S_oeis_a389677

lemma margin_of_pairs {n : ℕ} (hn : 2 ≤ n) {B : ℤ}
    (h : ∀ i : ℕ, 0 < i → i < n →
      B ≤ (prime (n - i) : ℤ) + prime (n + i) - 2 * prime n) : B ≤ a n := by
  have hex : {s : ℕ | ∃ i : ℕ, 0 < i ∧ i < n ∧
      s = prime (n - i) + prime (n + i)}.Nonempty :=
    ⟨_, 1, by omega, by omega, rfl⟩
  obtain ⟨i, hi, hi', he⟩ := Nat.sInf_mem hex
  unfold a nearbyPrimeSum
  rw [he, Nat.cast_add]
  exact h i hi hi'

lemma count_prime_eq {k : ℕ} (hk : 1 ≤ k) : Nat.primeCounting (prime k) = k := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  unfold Nat.primeCounting' prime
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

/-- For all large x, the same prime-counting bound works for every d with 8 ^ d < x. -/
lemma counting_tail :
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 8 ^ d < x → d * Nat.primeCounting x ≤ x := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (Real.log_pos (show (1:ℝ) < 2 by norm_num)))
  filter_upwards [h] with x hπ
  intro d hd
  rw [Nat.floor_natCast] at hπ
  have he : Real.log 4 + Real.log 2 = Real.log 8 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [he] at hπ
  have hl := Real.log_lt_log (show 0 < (8:ℝ)^d by positivity)
    (show (8 : ℝ)^d < x by exact_mod_cast hd)
  rw [Real.log_pow] at hl
  have hlog : 0 < Real.log x := lt_of_le_of_lt (by positivity) hl
  have ha := (le_div_iff₀ hlog).mp hπ
  have hb := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting x))
  have hc : (d : ℝ) * Nat.primeCounting x ≤ (x : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log 8 by positivity)
    linarith only [ha, hb]
  exact_mod_cast hc

lemma prime_superlinear (d : ℕ) : ∀ᶠ k in atTop, d * k ≤ prime k := by
  obtain ⟨X, hx⟩ := eventually_atTop.mp counting_tail
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (8 ^ d)] with k hk ht
  have hp : k - 1 + 2 ≤ prime k := Nat.add_two_le_nth_prime _
  have hu := hx (prime k) (by omega) d (by omega)
  rwa [count_prime_eq (lt_of_le_of_lt (Nat.zero_le _) ht)] at hu

/-- Choose the earliest minimizer, so there is strict separation to the left even for ties. -/
lemma first_support (d : ℕ) :
    ∃ n : ℕ,
      (∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ)) ∧
      (∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ)) := by
  classical
  let f : ℕ → ℤ := fun k => prime k - (d : ℤ) * k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (prime_superlinear d)
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(d : ℤ) * K, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [f]
    by_cases h : K ≤ k
    · have ht : (d : ℤ) * k ≤ prime k := by exact_mod_cast hK k h
      rw [neg_mul]
      have : 0 ≤ (d : ℤ) * K := by positivity
      omega
    · have ht := Nat.mul_le_mul_left d (le_of_not_ge h)
      have hs : (d : ℤ) * k ≤ (d : ℤ) * K := by exact_mod_cast ht
      rw [neg_mul]
      omega
  have hm : ∃ k, f k = sInf (Set.range f) := Int.csInf_mem (Set.range_nonempty f) hb
  refine ⟨Nat.find hm, ?_, ?_⟩
  · intro k
    exact (Nat.find_spec hm).le.trans (csInf_le hb (Set.mem_range_self k))
  · intro k hk
    change f (Nat.find hm) < f k
    rw [Nat.find_spec hm]
    exact lt_of_le_of_ne (csInf_le hb (Set.mem_range_self k)) (Ne.symm (Nat.find_min hm hk))

/-- Comparison with K+1 puts every index at most K above the low band. -/
lemma small_index_excess {d n K b : ℕ} (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (k : ℕ) (hk : k ≤ K) :
    (prime n : ℤ) - d * (n : ℤ) + b ≤ (prime k : ℤ) - d * (k : ℤ) := by
  have hs := hm (K + 1)
  push_cast at hs
  have ht : (d : ℤ) * k ≤ (d : ℤ) * K := by exact_mod_cast Nat.mul_le_mul_left d hk
  have hdp : (prime (K + 1) : ℤ) + b ≤ d := by exact_mod_cast hd
  linarith only [hs, ht, hdp, Int.natCast_nonneg (prime k)]

/-- A left excess t would give p(k) = p(n) + t modulo every divisor of d. -/
lemma exclude_small_shifts {d n K b : ℕ} (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (hf : ∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ))
    (hs : ∀ t : ℕ, 0 < t → t < b →
      ∃ q : ℕ, 1 < q ∧ q ≤ K ∧ q ∣ d ∧ q ∣ prime n + t)
    (k : ℕ) (hk : k < n) :
    (prime n : ℤ) - d * (n : ℤ) + b ≤ (prime k : ℤ) - d * (k : ℤ) := by
  by_cases h : k ≤ K
  · exact small_index_excess hd hm k h
  by_contra! he
  have hpos := hf k hk
  let t : ℕ := ((prime k : ℤ) - d * (k : ℤ) - (prime n - d * (n : ℤ))).toNat
  have ht : (t : ℤ) = (prime k : ℤ) - d * (k : ℤ) - (prime n - d * (n : ℤ)) :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨q, hq, hK, hqd, hqn⟩ := hs t (by omega) (by omega)
  have heq : prime n + t + d * k = prime k + d * n := by
    zify
    linarith only [ht]
  have hqk : q ∣ prime k := by
    have hh : q ∣ prime k + d * n := heq ▸ dvd_add hqn (dvd_mul_of_dvd_left hqd k)
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hqd n)).mpr hh
  have hp : Nat.Prime (prime k) := Nat.prime_nth_prime _
  have hle : k - 1 + 2 ≤ prime k := Nat.add_two_le_nth_prime _
  rcases hp.eq_one_or_self_of_dvd q hqk with h1 | h2 <;> omega

lemma margin_at_contact {d n K b : ℕ} (hn : 2 ≤ n) (hd : prime (K + 1) + b ≤ d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ))
    (hf : ∀ k : ℕ, k < n → (prime n : ℤ) - d * (n : ℤ) < (prime k : ℤ) - d * (k : ℤ))
    (hs : ∀ t : ℕ, 0 < t → t < b →
      ∃ q : ℕ, 1 < q ∧ q ≤ K ∧ q ∣ d ∧ q ∣ prime n + t) : (b : ℤ) ≤ a n := by
  apply margin_of_pairs hn
  intro i hi hi'
  have hl := exclude_small_shifts hd hm hf hs (n-i) (by omega)
  have hr := hm (n+i)
  rw [Nat.cast_sub hi'.le] at hl
  rw [Nat.cast_add] at hr
  linarith only [hl, hr]

lemma late_contact {d n N : ℕ} (hd : prime (N+1) < d)
    (hm : ∀ k : ℕ, (prime n : ℤ) - d * (n : ℤ) ≤ (prime k : ℤ) - d * (k : ℤ)) :
    N < n := by
  by_contra! he
  have hu := small_index_excess (b := 1) hd hm n he
  omega

/-- The unconditional level two follows by choosing even slopes and using oddness. -/
lemma level_two : ∃ᶠ n in atTop, (2 : ℤ) ≤ a n := by
  rw [frequently_atTop]
  intro N
  let d := 2 * (prime (N+1) + prime 3 + 2)
  have hd : prime (N+1) < d := by unfold d; omega
  have hd' : prime (2+1) + 2 ≤ d := by change prime 3 + 2 ≤ d; unfold d; omega
  obtain ⟨n, hm, hf⟩ := first_support d
  have hn : 2 < n := late_contact (N := 2) (by omega) hm
  refine ⟨n, (late_contact hd hm).le, ?_⟩
  change ((2 : ℕ) : ℤ) ≤ a n
  apply margin_at_contact hn.le hd' hm hf
  intro t ht ht'
  have hp : Nat.Prime (prime n) := Nat.prime_nth_prime _
  have hg : n - 1 + 2 ≤ prime n := Nat.add_two_le_nth_prime _
  have ho := hp.eq_two_or_odd
  exact ⟨2, by omega, le_rfl, dvd_mul_right _ _, by omega⟩

end OMA.Proofs.A389677LevelTwo

theorem OMA.solution : OMA.R_oeis_a389677_R1.H1 := by
  exact OMA.Proofs.A389677LevelTwo.level_two
