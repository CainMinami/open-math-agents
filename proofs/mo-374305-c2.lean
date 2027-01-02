import OMAStatements.S_mo_374305_c2

open OMA.S_mo_374305_c2 Filter Finset Real

namespace FactorialSieve

private lemma totient_bound (m i : ℕ) : (i * m).totient ≤ i * m.totient := by
  induction i using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a * m
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left p ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

private lemma gain (k : ℕ) :
    log (↑(k + 1 : ℕ) : ℝ) * k.factorial.totient ≤ k.factorial := by
  let d := k.factorial
  have hd : 0 < d := Nat.factorial_pos k
  have sub : Icc 1 k ⊆ d.divisors := by
    intro i hi
    obtain ⟨hi, hik⟩ := mem_Icc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hi hik, hd.ne'⟩
  calc
    _ ≤ (harmonic k : ℝ) * d.totient :=
      mul_le_mul_of_nonneg_right (log_add_one_le_harmonic k) (by positivity)
    _ = ∑ i ∈ Icc 1 k, (i : ℝ)⁻¹ * d.totient := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, sum_mul]
    _ ≤ ∑ i ∈ Icc 1 k, ((d / i).totient : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hip : 0 < i := (mem_Icc.mp hi).1
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < i)]
      have h := totient_bound (d / i) i
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (sub hi)).1] at h
      exact_mod_cast h
    _ ≤ ∑ i ∈ d.divisors, ((d / i).totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = (d : ℝ) := by
      exact_mod_cast (Nat.sum_div_divisors d Nat.totient).trans (Nat.sum_totient d)

private lemma diagonal (k : ℕ) (hk : 4 ≤ k) : 2 ≤ power k k.sqrt := by
  have hs : 2 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hl : 0 < log k.sqrt := log_pos (by exact_mod_cast (show 1 < k.sqrt from hs))
  have ht := Nat.totient_pos.mpr (Nat.factorial_pos k)
  unfold power
  rw [le_div_iff₀ hl, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (gain k)
  have h : (k.sqrt : ℝ) ^ 2 ≤ ↑(k + 1 : ℕ) := by
    exact_mod_cast (Nat.sqrt_le' k).trans (Nat.le_succ k)
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h

private lemma keeps (N : ℕ) : (candidates N).filter Nat.Prime = N.primesLE := by
  ext p
  simp only [candidates, mem_filter, mem_Icc, Nat.mem_primesLE]
  constructor
  · exact fun h => ⟨h.1.1.2, h.2⟩
  · rintro ⟨hle, hp⟩
    exact ⟨⟨⟨hp.two_le, hle⟩, fun k _ hk =>
      (Nat.coprime_of_lt_prime (Nat.factorial_pos k).ne' hk hp).symm⟩, hp⟩

private lemma diverges (x : ℕ → ℕ) (hx : ∀ k ≥ 4, 1 ≤ x k ∧ x k ≤ k.factorial) :
    ¬ Summable (fun k => 1 / log (row k (x k) : ℝ)) := by
  intro h
  let f : ℕ → ℝ := fun k => 1 / ((k : ℝ) * log k)
  have hs : Summable f := by
    apply Summable.of_norm_bounded_eventually_nat (h.mul_left 3)
    filter_upwards [eventually_ge_atTop 4] with k hk
    have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hl := log_pos hk'
    have hr : 1 < (row k (x k) : ℝ) := by
      have hp := (hx k hk).1
      exact_mod_cast (show 1 < row k (x k) from
        Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.factorial_pos k) hp))
    have hb : row k (x k) ≤ k ^ (3 * k) := by
      have h1 := Nat.factorial_le_pow k
      have h2 := (Nat.self_le_factorial k).trans h1
      calc
        _ ≤ k ^ k * k ^ k + 1 := Nat.add_le_add_right
          (Nat.mul_le_mul h1 ((hx k hk).2.trans h1)) _
        _ ≤ (k ^ k) ^ 3 := by
          have h3 : 2 ≤ k ^ k := by omega
          nlinarith [Nat.mul_le_mul_left ((k ^ k)^2) h3]
        _ = _ := by rw [← pow_mul, Nat.mul_comm k 3]
    have hb' : log (row k (x k) : ℝ) ≤ 3 * ((k : ℝ) * log k) := by
      have hu := log_le_log (zero_lt_one.trans hr)
        (show (row k (x k) : ℝ) ≤ (k : ℝ) ^ (3*k) by exact_mod_cast hb)
      rw [log_pow] at hu
      push_cast at hu
      linarith
    dsimp [f]
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (log_pos hr)]
    linarith
  have hnonneg : 0 ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hl := log_pos (show (1 : ℝ) < k by exact_mod_cast (show 1 < k from hk))
    change 0 ≤ 1 / ((k : ℝ) * log k)
    positivity
  have hm : ∀ᶠ k in atTop, f (k+1) ≤ f k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k from hk)
    have hl := log_pos hk'
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    all_goals first | positivity | omega
  have hc := (summable_condensed_iff_of_eventually_nonneg hnonneg hm).mpr hs
  apply Real.not_summable_one_div_natCast
  refine (hc.mul_left (log 2)).congr ?_
  intro k
  dsimp [f]
  push_cast
  rw [log_pow]
  by_cases h0 : k = 0
  · simp [h0]
  have hlog := log_pos (show (1 : ℝ) < 2 by norm_num)
  field_simp

private lemma sparse (B : ℕ) : ∀ᶠ N in atTop, B * (candidates N).card ≤ N := by
  obtain ⟨k, hk⟩ := ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (↑(2 * B : ℕ))).exists
  let d := k.factorial
  have hd : d ≠ 0 := (Nat.factorial_pos k).ne'
  have hratio : 2 * B * d.totient ≤ d := by
    have hk' : (↑(2 * B : ℕ) : ℝ) ≤ log (↑(k+1 : ℕ) : ℝ) := by
      refine le_trans hk ?_
      simp only [Function.comp_apply]
      by_cases h : k = 0
      · simp [h]
      exact log_le_log (by positivity) (by gcongr; omega)
    exact_mod_cast (mul_le_mul_of_nonneg_right hk'
      (Nat.cast_nonneg (α := ℝ) d.totient)).trans (gain k)
  filter_upwards [eventually_ge_atTop (2 * B * (d + 1 + d.totient) + 1)] with N hN
  have hcard : (candidates N).card ≤ d + 1 + d.totient * ((N + 1) / d + 1) := by
    have sub : candidates N ⊆ range (d+1) ∪
        ((Ico 0 (0 + (N+1))).filter fun m => d.Coprime m) := by
      intro m hm
      obtain ⟨hmN, hc⟩ := mem_filter.mp hm
      rcases le_or_gt m d with h | h
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · have hkm : k < m := (Nat.self_le_factorial k).trans_lt h
        exact mem_union_right _ (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨Nat.zero_le _, by have := (mem_Icc.mp hmN).2; omega⟩,
            hc k (mem_range.mpr hkm) h⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_range]
    exact Nat.add_le_add_left (Nat.Ico_filter_coprime_le 0 (N+1) hd) _
  have hmul := (Nat.mul_le_mul_right ((N+1)/d) hratio).trans (Nat.mul_div_le (N+1) d)
  have hh := Nat.mul_le_mul_left (2 * B) hcard
  nlinarith only [hh, hN, hmul]

private lemma scale (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, A * m.primeCounting < (16 * (A+1) * m).primeCounting := by
  let D := 16 * (A+1)
  have hd : 1 < D := by unfold D; omega
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  filter_upwards [hu, eventually_gt_atTop D] with m hu hm
  rw [Nat.floor_natCast] at hu
  have hm' : (1 : ℝ) < m := by exact_mod_cast hd.trans hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm'
  have hml := log_pos hm'
  have hdm : (1 : ℝ) < ↑(D*m : ℕ) := by
    exact_mod_cast (show 1 < D*m from one_lt_mul_of_lt_of_le hd (hd.trans hm).le)
  have hdm0 := zero_lt_one.trans hdm
  have hdm1 : log ((↑(D*m : ℕ) : ℝ) + 1) ≤ 2 * log m := by
    have hh : (↑(D*m : ℕ) : ℝ) + 1 ≤ (m : ℝ)^2 := by
      exact_mod_cast (show D*m+1 ≤ m^2 by nlinarith)
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) hh
  have hdm2 : log (↑(D*m : ℕ) : ℝ) ≤ 2 * log m :=
    (log_le_log hdm0 (by linarith : (↑(D*m : ℕ) : ℝ) ≤ ↑(D*m : ℕ) + 1)).trans hdm1
  have hc : log 4 + 1 ≤ 3 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have bound : (A : ℝ) * m.primeCounting < (↑(D*m).primeCounting : ℝ) := by
    calc
      _ ≤ (A : ℝ) * ((log 4 + 1) * m / log m) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (A : ℝ) * (3 * m / log m) := by gcongr
      _ < ((↑(D*m : ℕ) : ℝ) * log 2 - log ((↑(D*m : ℕ) : ℝ) + 1)) /
          log (↑(D*m : ℕ) : ℝ) := by
        rw [lt_div_iff₀ (log_pos hdm)]
        calc
          _ ≤ (A : ℝ) * (3 * m / log m) * (2 * log m) :=
            mul_le_mul_of_nonneg_left hdm2 (by positivity)
          _ = 6 * A * m := by field_simp; ring
          _ < (↑(D*m : ℕ) : ℝ) * (1/2) - 2 * m := by
            unfold D
            push_cast
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) hm0.le]
          _ ≤ _ := by
            have hhalf : (1 : ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
            exact sub_le_sub (mul_le_mul_of_nonneg_left hhalf hdm0.le)
              (hdm1.trans (by linarith [log_le_sub_one_of_pos hm0]))
      _ ≤ _ := Chebyshev.pi_ge (D*m)
  exact_mod_cast bound

private lemma boost (b A : ℕ) : ∀ᶠ N in atTop,
    A * Nat.primeCounting (row b (candidates N).card) <
      ((candidates N).filter Nat.Prime).card := by
  let D := 16 * (A+1)
  have hlarge : Tendsto (fun N => row b (candidates N).card) atTop atTop := by
    refine tendsto_atTop_mono (f := Nat.primeCounting) ?_ Nat.tendsto_primeCounting
    intro N
    calc
      N.primeCounting = ((candidates N).filter Nat.Prime).card := by rw [keeps, Nat.primesLE_card_eq_primeCounting]
      _ ≤ (candidates N).card := card_filter_le _ _
      _ ≤ row b (candidates N).card := Nat.le_succ_of_le
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b))
  filter_upwards [hlarge.eventually (scale A), sparse (2 * D * b.factorial),
    eventually_ge_atTop (2 * D)] with N hscale hs hN
  rw [keeps, Nat.primesLE_card_eq_primeCounting]
  refine hscale.trans_le (Nat.monotone_primeCounting ?_)
  change D * (b.factorial * (candidates N).card + 1) ≤ N
  nlinarith only [hs, hN]

end FactorialSieve

open FactorialSieve in
theorem OMA.solution : type_of% @OMA.S_mo_374305_c2.main := by
  refine ⟨diagonal, ?_, diverges, keeps, boost⟩
  intro p hp k hk
  have hd : p ∣ k.factorial * k.sqrt := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hk) _
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
