import OMAStatements.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers_c2
open OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers_c2 Filter Finset Real
noncomputable section

private def base (p : ℕ) : ℕ := 2 ^ (p / 5 + 1)
private def A (p : ℕ) : ℝ := base p
private def B (p : ℕ) : ℝ := A p ^ 2

private lemma big (p : ℕ) (hp : 40 ≤ p) : 2 * (p : ℝ) ≤ A p := by
  have aux (n : ℕ) (hn : 8 ≤ n) : 10 * (n+1) ≤ 2^(n+1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  unfold A base
  exact_mod_cast (show 2*p ≤ 2^(p/5+1) by have := aux (p/5) (by omega); omega)

private lemma bounds (p : ℕ) (hp : 40 ≤ p) :
    0 < A p ∧ A p < B p ∧ 2 * (p : ℝ) ≤ B p ∧ B p ^ 2 < (mersenne p : ℝ) := by
  have h := big p hp
  have h' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  unfold B
  refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
  unfold A base
  norm_cast
  rw [← pow_mul, ← pow_mul]
  let m := (p / 5 + 1) * (2 * 2)
  have hh : (2:ℕ)^(m+2) ≤ 2^p := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  rw [pow_add] at hh
  change 2^m < 2^p - 1
  have : 0 < (2:ℕ)^m := by positivity
  norm_num at hh
  omega

private lemma impossibleFive (p : ℕ) (hp : 40 ≤ p) :
    (hits p (A p) (B p)).card ≠ 5 := by
  intro he
  let S := hits p (A p) (B p)
  have hm : 0 < mersenne p := by
    change 0 < 2^p - 1
    have := Nat.lt_two_pow_self (n := p)
    omega
  have hx : 2^p ≤ mersenne p := calc
    2^p ≤ (2:ℕ)^((p/5+1)*5) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = base p ^ S.card := by rw [pow_mul, show S.card = 5 from he]; rfl
    _ = ∏ _q ∈ S, base p := by rw [prod_const]
    _ ≤ ∏ q ∈ S, q := by
      apply prod_le_prod (by intros; omega)
      intro q hq
      have h : (base p : ℝ) ≤ q := (mem_filter.mp hq).2.1
      exact_mod_cast h
    _ ≤ ∏ q ∈ (mersenne p).primeFactors, q := by
      apply prod_le_prod_of_subset_of_one_le (filter_subset _ _) (by intros; omega)
      exact fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le
    _ ≤ mersenne p := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)
  unfold mersenne at hx hm
  omega

private lemma rateEq (p : ℕ) (hp : 40 ≤ p) :
    rate p (A p) (B p) = log 2 := by
  have h := big p hp
  have h' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  have hl := (log_pos (show 1 < A p by linarith)).ne'
  unfold rate B
  rw [max_eq_left h, log_pow, mul_div_cancel_right₀ _ hl]
  norm_num

private def mass : ℝ := exp (-(log 2)) * log 2 ^ 5 / Nat.factorial 5

private lemma gap (n : ℕ) (hn : 40 ≤ n) : discrepancy A B 5 n = -mass := by
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hs : (sample n).Nonempty := ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le,h2⟩,hp⟩⟩
  have hc : ((sample n).card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold discrepancy
  rw [show (∑ p ∈ sample n, ((if (hits p (A p) (B p)).card = 5 then (1 : ℝ) else 0) -
    exp (-(rate p (A p) (B p))) * rate p (A p) (B p) ^ 5 / Nat.factorial 5)) =
      ∑ _p ∈ sample n, -mass from by
        apply sum_congr rfl
        intro q hq
        have h := hn.trans (mem_Icc.mp (mem_filter.mp hq).1).1
        rw [if_neg (impossibleFive q h), rateEq q h, zero_sub]
        rfl]
  rw [sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers_c2.main) := by
  intro H
  have ht : Tendsto (fun p => B p / A p) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop (max n 40)] with p hp
    obtain ⟨h1,h2⟩ := max_le_iff.mp hp
    have h3 : (n : ℝ) ≤ p := by exact_mod_cast h1
    unfold B
    rw [sq, mul_div_cancel_right₀ _ (bounds p h2).1.ne']
    linarith [big p h2, Nat.cast_nonneg (α := ℝ) p]
  have hz := H A B ((eventually_ge_atTop 40).mono fun p hp _ => bounds p hp)
    (ht.mono_left inf_le_left) 5
  have hg : Tendsto (discrepancy A B 5) atTop (nhds (-mass)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 40).mono fun n hn => (gap n hn).symm)
  have he := tendsto_nhds_unique hz hg
  have hm : 0 < mass := by
    unfold mass
    have := log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  linarith
end
