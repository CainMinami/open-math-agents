import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1

/-!
# Two scales of a positive Euler product for prime Euclid numbers
-/

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H2.R1
-- Credit: @kumagi
-- The perfect power argument adapts Pavel Kozlov, https://mathoverflow.net/a/513044

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H2_R1

open EuclidNumbers PrimorialPrime Finset Filter
open scoped Classical

/-- Euclid numbers have no representation as a nontrivial perfect power. -/
def H1 : Prop := ∀ n a k : ℕ, 1 < k → Euclid n ≠ a^k

/-- The prefix mass at scale 1/8 is unbounded. -/
def H2 : Prop := ∀ B : ℝ, ∃ N : ℕ, B <
  ∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n)))))

/-- Along arbitrarily late prefixes doubling the scale at most triples the mass. -/
def H3 : Prop := ∀ M : ℕ, ∃ N ≥ M,
  (∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (4 * Real.log (Euclid n)))))) ≤
    3 * ∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n)))))

lemma euclid_large (n : ℕ) : 1 < Euclid n := by
  rw [euclid_eq_kthPrimorial_add_one]
  have h : 0 < Nat.kthPrimorial n := prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  omega

lemma prefix_sqfree (n : ℕ) : Squarefree (Nat.kthPrimorial n) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_nth_prime i)
      (Nat.prime_nth_prime j)).mpr (fun h => hij (Nat.nth_injective Nat.infinite_setOfPred_prime h)))
  · exact fun i _ => (Nat.prime_nth_prime i).squarefree

lemma prefix_dvd {n p : ℕ} (hp : p.Prime) (hi : Nat.count Nat.Prime p < n) :
    p ∣ Nat.kthPrimorial n := by
  have h := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr hi)
  rwa [Nat.nth_count hp] at h

lemma base_large {n a k : ℕ} (hk : 0 < k) (he : Euclid n = a^k) :
    Nat.kthPrimorial n ≤ a^n := by
  have ha : 1 < a := by
    by_contra! h
    have := Nat.pow_le_pow_left h k
    rw [one_pow, ← he] at this
    exact (euclid_large n).not_ge this
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ha.ne'
  have hn : n ≤ Nat.count Nat.Prime p := by
    by_contra! h
    have h1 := hd.trans (dvd_pow_self a hk.ne')
    rw [← he, euclid_eq_kthPrimorial_add_one] at h1
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (prefix_dvd hp h)).mpr h1)
  unfold Nat.kthPrimorial
  apply le_trans (Finset.prod_le_pow_card _ _ a ?_) (by rw [card_range])
  intro i hi
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) ((mem_range.mp hi).trans_le hn)
  rw [Nat.nth_count hp] at h
  exact h.le.trans (Nat.le_of_dvd (by omega) hd)

/-- A prime exponent must itself occur in the prefix, since otherwise its
index is at least n and its value is at least n+2. -/
lemma exponent_dvd {n a q : ℕ} (hq : q.Prime) (he : Euclid n = a^q) :
    q ∣ Nat.kthPrimorial n := by
  have h := base_large hq.pos he
  have ha : 2 ≤ a := by
    by_contra! hl
    have ht := Nat.pow_le_pow_left (show a ≤ 1 by omega) q
    rw [one_pow, ← he] at ht
    exact (euclid_large n).not_ge ht
  apply prefix_dvd hq
  by_contra! hi
  have hl := Nat.add_two_le_nth_prime (Nat.count Nat.Prime q)
  rw [Nat.nth_count hq] at hl
  have hq' : n+2 ≤ q := by omega
  have hp := Nat.pow_le_pow_right (show 0 < a by omega) hq'
  rw [pow_add, ← he, euclid_eq_kthPrimorial_add_one] at hp
  have hpow : 1 ≤ a^n := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left (a^n) (Nat.pow_le_pow_left ha 2)]

lemma no_prime_power {n a q : ℕ} (hq : q.Prime) (he : Euclid n = a^q) : False := by
  have hd := exponent_dvd hq he
  have : Fact q.Prime := ⟨hq⟩
  have ha : (a : ZMod q) = 1 := by
    rw [← ZMod.pow_card (a : ZMod q), ← Nat.cast_pow, ← he, euclid_eq_kthPrimorial_add_one,
      Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add, Nat.cast_one]
  have ha0 : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, zero_pow hq.ne_zero] at he
    have := euclid_large n
    omega
  have h1 : q ∣ a - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha0, ha, Nat.cast_one, sub_self]
  have h2 : q ∣ ∑ i ∈ range q, a^i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp [Nat.cast_pow, ha]
  apply (Nat.squarefree_iff_prime_squarefree.mp (prefix_sqfree n)) q hq
  have hprod := Nat.mul_dvd_mul h2 h1
  rw [geom_sum_mul_of_one_le ha0, ← he, euclid_eq_kthPrimorial_add_one,
    Nat.add_sub_cancel] at hprod
  exact hprod

theorem powers_excluded : H1 := by
  intro n a k hk he
  obtain ⟨q,hq,j,hj⟩ := Nat.exists_prime_and_dvd hk.ne'
  rw [hj, mul_comm, pow_mul] at he
  exact no_prime_power hq he

lemma scale_range {n p : ℕ} (hp : p ∈ (Euclid n).primeFactors) :
    7 / 8 ≤ Real.exp (-Real.log p / (8 * Real.log (Euclid n))) ∧
    Real.exp (-Real.log p / (8 * Real.log (Euclid n))) ≤ 1 := by
  have hu : (1 : ℝ) < Euclid n := by exact_mod_cast euclid_large n
  have hv : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hw : (p : ℝ) ≤ Euclid n := by
    exact_mod_cast Nat.le_of_dvd (zero_lt_one.trans (euclid_large n))
      (Nat.dvd_of_mem_primeFactors hp)
  have hl := Real.log_pos hu
  have hm := Real.log_le_log (zero_lt_one.trans hv) hw
  constructor
  · apply le_trans _ (Real.add_one_le_exp _)
    have h : -(1/8 : ℝ) ≤ -Real.log p / (8 * Real.log (Euclid n)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.log_pos hv).le) (by positivity))

lemma mass_nonneg (n : ℕ) : 0 ≤ (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n))))) :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (scale_range hp).2

lemma mass_double (n : ℕ) :
    (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (4 * Real.log (Euclid n))))) =
    (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n))))) *
      ∏ p ∈ (Euclid n).primeFactors, (1 + Real.exp (-Real.log p / (8 * Real.log (Euclid n)))) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  rw [show -Real.log p / (4 * Real.log (Euclid n)) =
      -Real.log p / (8 * Real.log (Euclid n)) + -Real.log p / (8 * Real.log (Euclid n)) by ring,
    Real.exp_add]
  ring

lemma two_factors (h : H1) {n : ℕ} (hn : ¬ (Euclid n).Prime) :
    2 ≤ (Euclid n).primeFactors.card := by
  apply Finset.one_lt_card_iff_nontrivial.mpr
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (euclid_large n)).mp
  intro hpow
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hpow
  by_cases h1 : k = 1
  · rw [← he, h1, pow_one] at hn
    exact hn hp
  exact h n p k (by omega) he.symm

/-- A composite forces a factor of at least (15/8)² in the doubled product. -/
lemma composite_growth (h : H1) {n : ℕ} (hn : ¬ (Euclid n).Prime) :
    (7/2) * (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n))))) ≤ (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (4 * Real.log (Euclid n))))) := by
  rw [mass_double, mul_comm (7/2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg n)
  calc
    (7/2 : ℝ) ≤ (15/8 : ℝ)^2 := by norm_num
    _ ≤ (15/8 : ℝ)^((Euclid n).primeFactors.card) :=
      pow_le_pow_right₀ (by norm_num) (two_factors h hn)
    _ = ∏ _p ∈ (Euclid n).primeFactors, (15/8 : ℝ) := by rw [prod_const]
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num)
      (fun p hp => by linarith [(scale_range hp).1])

lemma point_bound (h : H1) (n : ℕ) :
    (7/2) * (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n))))) ≤
    (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (4 * Real.log (Euclid n))))) + (13/64) * (if (Euclid n).Prime then (1 : ℝ) else 0) := by
  by_cases hp : (Euclid n).Prime
  · have hm : Euclid n ∈ (Euclid n).primeFactors := by rw [hp.primeFactors, mem_singleton]
    obtain ⟨hl,hu⟩ := scale_range hm
    rw [mass_double, hp.primeFactors, prod_singleton, prod_singleton, if_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
  · rw [if_neg hp, mul_zero, add_zero]
    exact composite_growth h hp

/-- A finite counting inequality. No average law enters this bound. -/
theorem count_bound (h : H1) (N : ℕ) :
    (7/2) * (∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n)))))) ≤
    (∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (4 * Real.log (Euclid n)))))) +
      (13/64) * (((range N).filter fun n => (Euclid n).Prime).card : ℝ) := by
  have hh := sum_le_sum (s := range N) (fun n _ => point_bound h n)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole] at hh
  exact hh

/-- Low doubling forces a prime count at least 32/13 times the smaller mass. -/
theorem many_indices (h : H1) (hu : H2) (hd : H3) (B : ℝ) :
    ∃ N : ℕ, B < (((range N).filter fun n => (Euclid n).Prime).card : ℝ) := by
  obtain ⟨M,hM⟩ := hu (13/32 * B)
  obtain ⟨N,hN,hs⟩ := hd M
  have hmono := sum_le_sum_of_subset_of_nonneg (range_mono hN)
    (f := fun n => (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n)))))) (fun n _ _ => mass_nonneg n)
  refine ⟨N, ?_⟩
  linarith only [hM, hmono, hs, count_bound h N]

/-- A prime contributes at least 1/9 to the smaller mass. -/
theorem count_upper (N : ℕ) :
    (((range N).filter fun n => (Euclid n).Prime).card : ℝ) ≤
    9 * ∑ n ∈ range N, (∏ p ∈ (Euclid n).primeFactors, (1 - Real.exp (-Real.log p / (8 * Real.log (Euclid n))))) := by
  rw [← sum_boole, mul_sum]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : (Euclid n).Prime
  · rw [if_pos hp, hp.primeFactors, prod_singleton]
    have hl : 0 < Real.log (Euclid n) := Real.log_pos (by exact_mod_cast euclid_large n)
    rw [show -Real.log (Euclid n) / (8 * Real.log (Euclid n)) = -(1/8 : ℝ) by field_simp,
      Real.exp_neg, inv_eq_one_div]
    have ht := Real.add_one_le_exp (1/8)
    have hu : 1 / Real.exp (1/8) ≤ 8/9 :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    linarith
  · rw [if_neg hp]
    exact mul_nonneg (by norm_num) (mass_nonneg n)

theorem main : H1 → H2 → H3 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1.H2 := by
  intro h hu hd
  change {n : ℕ | (Euclid n).Prime}.Infinite
  intro hf
  have hfin : {n : ℕ | (Euclid n).Prime}.Finite := hf
  obtain ⟨N,hN⟩ := many_indices h hu hd hfin.toFinset.card
  have hsub : ((range N).filter fun n => (Euclid n).Prime) ⊆ hfin.toFinset := by
    intro n hn
    exact hfin.mem_toFinset.mpr (mem_filter.mp hn).2
  exact hN.not_ge (Nat.cast_le.mpr (card_le_card hsub))

theorem from_two_scales : H2 → H3 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1.H2 :=
  main powers_excluded

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H2_R1
