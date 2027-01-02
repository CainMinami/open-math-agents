import OMAReductions.R_oeis_a374464_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Copied strong endpoint proof (already merged in proofs/oeis-a374464.R1.H1.lean)
namespace OMA.R_oeis_a374464_R1

open OMA.S_oeis_a374464 (S nextPrime oddPart A003961)

theorem nextPrime_le_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    nextPrime p ≤ q := by
  unfold nextPrime
  have hcount : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
    have hpeq : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime (p + 1) := by
      rw [Nat.count_succ, if_pos hp]
    rw [hpeq]
    exact Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hlt)
  calc
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
          Nat.nth_monotone Nat.infinite_setOfPred_prime hcount
    _ = q := Nat.nth_count hq

theorem sigma_A003961_squarefree {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.sigma 1 (A003961 n) =
      ∏ p ∈ n.primeFactors, (nextPrime p + 1) := by
  have hprod : ArithmeticFunction.sigma 1 (A003961 n) =
      ∏ p ∈ n.primeFactors,
        ArithmeticFunction.sigma 1 ((nextPrime p) ^ n.factorization p) := by
    unfold A003961
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
    intro p hp q hq hpq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (nextPrime_prime p) (nextPrime_prime q)).mpr
    intro heq
    exact hpq (nextPrime_inj (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) heq)
  rw [hprod]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hfac : n.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hsq hpp (Nat.dvd_of_mem_primeFactors hp)
  rw [hfac, ArithmeticFunction.sigma_one_apply_prime_pow (nextPrime_prime p)]
  simp

theorem oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b := by
  simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using Nat.ordCompl_mul a b 2

theorem oddPart_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    oddPart (∏ i ∈ s, f i) = ∏ i ∈ s, oddPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddPart]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, oddPart_mul, ih]

theorem oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by
  rw [oddPart]
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) (pow_pos (by norm_num) _)

theorem oddPart_squarefree_eq_prod {n : ℕ} (hsq : Squarefree n) :
    oddPart n = ∏ p ∈ n.primeFactors.erase 2, p := by
  classical
  have hodd_one : oddPart 1 = 1 := by
    simp [oddPart]
  have hodd_prod : ∀ s : Finset ℕ, oddPart (∏ p ∈ s, p) = ∏ p ∈ s, oddPart p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hodd_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, oddPart_mul, ih]
  have hodd_of_prime_ne_two : ∀ {p : ℕ}, p.Prime → p ≠ 2 → oddPart p = p := by
    intro p hp hpne
    have hnot : ¬ 2 ∣ p := by
      intro hdvd
      have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
      exact hpne h2.symm
    simp [oddPart, padicValNat.eq_zero_of_not_dvd hnot]
  have hodd_two : oddPart 2 = 1 := by
    have h := Nat.ordCompl_self_pow (p := 2) (k := 1) Nat.prime_two
    simpa only [pow_one, oddPart, Nat.factorization_def _ Nat.prime_two] using h
  have hprod : oddPart n = ∏ p ∈ n.primeFactors, oddPart p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact hodd_prod n.primeFactors
  rw [hprod]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase n.primeFactors oddPart h2, hodd_two, one_mul]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact hodd_of_prime_ne_two hpp (Finset.mem_erase.mp hp).1
  · rw [Finset.erase_eq_of_notMem h2]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact hodd_of_prime_ne_two hpp (fun h => h2 (h ▸ hp))

/-- An even positive number has odd part at most half of itself. -/
private lemma oddPart_le_half_of_even {m : ℕ} (hm0 : m ≠ 0) (hm : 2 ∣ m) :
    oddPart m ≤ m / 2 := by
  have hfac : 1 ≤ m.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hm0).mp hm
  have hpad : 1 ≤ padicValNat 2 m := by
    simpa only [Nat.factorization_def m Nat.prime_two] using hfac
  have hpow : 2 ≤ 2 ^ padicValNat 2 m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ padicValNat 2 m := Nat.pow_le_pow_right (by norm_num) hpad
  calc
    oddPart m = m / 2 ^ padicValNat 2 m := rfl
    _ ≤ m / 2 := Nat.div_le_div_left hpow (by norm_num : 0 < 2)

theorem oddPart_nextPrime_add_one_two : oddPart (nextPrime 2 + 1) = 1 := by
  have hcount : Nat.count Nat.Prime 2 = 0 := by
    apply Nat.count_of_forall_not
    intro m hm hprime
    have := hprime.two_le
    omega
  have hnext : nextPrime 2 = 3 := by
    unfold nextPrime
    rw [hcount, Nat.nth_prime_one_eq_three]
  rw [hnext]
  have hpad : padicValNat 2 4 = 2 := by
    simpa using padicValNat.prime_pow (p := 2) 2
  rw [oddPart, hpad]
  norm_num

theorem oddPart_nextPrime_add_one_le {p : ℕ} (hp : p.Prime) :
    oddPart (nextPrime p + 1) ≤ p := by
  obtain ⟨q, hq, hpq, hqle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hnext_le : nextPrime p ≤ q := nextPrime_le_of_prime_lt hp hq hpq
  have hnext_le' : nextPrime p ≤ 2 * p := hnext_le.trans hqle
  have hnext_prime : (nextPrime p).Prime := nextPrime_prime p
  have hp_lt : p < nextPrime p := prime_lt_nextPrime hp
  have hp2 : 2 ≤ p := hp.two_le
  have hnext_ne_two : nextPrime p ≠ 2 := by omega
  have hodd : Odd (nextPrime p) := hnext_prime.odd_of_ne_two hnext_ne_two
  have h2dvd : 2 ∣ nextPrime p + 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hm0 : nextPrime p + 1 ≠ 0 := by omega
  have hhalf := oddPart_le_half_of_even hm0 h2dvd
  have hdiv : (nextPrime p + 1) / 2 ≤ p := by
    rw [Nat.div_le_iff_le_mul (by norm_num : 0 < 2)]
    omega
  exact hhalf.trans hdiv

theorem oddPart_nextPrime_add_one_lt_of_five_le
    (bridge : ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    oddPart (nextPrime p + 1) < p := by
  obtain ⟨q, hq, hpq, hqle⟩ := bridge p hp h5
  have hnext_le : nextPrime p ≤ q := nextPrime_le_of_prime_lt hp hq hpq
  have hnext_le' : nextPrime p ≤ 2 * p - 2 := hnext_le.trans hqle
  have hnext_prime : (nextPrime p).Prime := nextPrime_prime p
  have hp_lt : p < nextPrime p := prime_lt_nextPrime hp
  have hp2 : 2 ≤ p := by omega
  have hnext_ne_two : nextPrime p ≠ 2 := by omega
  have hodd : Odd (nextPrime p) := hnext_prime.odd_of_ne_two hnext_ne_two
  have h2dvd : 2 ∣ nextPrime p + 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hm0 : nextPrime p + 1 ≠ 0 := by omega
  have hhalf := oddPart_le_half_of_even hm0 h2dvd
  have hdiv : (nextPrime p + 1) / 2 ≤ p - 1 := by
    rw [Nat.div_le_iff_le_mul (by norm_num : 0 < 2)]
    omega
  have hlt : p - 1 < p := Nat.sub_lt (by omega) (by norm_num)
  exact lt_of_le_of_lt (hhalf.trans hdiv) hlt

/-- A prime in the interval `(b - 1, 2 * a - 2]` works uniformly for all primes
`p` in `[a, b)`. -/
private lemma endpoint_of_mem {p a b q : ℕ} (ha : a ≤ p) (hb : p < b)
    (hqprime : q.Prime) (hqlow : b - 1 < q) (hqhigh : q ≤ 2 * a - 2) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2 := by
  refine ⟨q, hqprime, ?_, ?_⟩ <;> omega

/-- For every prime `p` with `5 ≤ p < 512`, there is a prime `q` with
`p < q ≤ 2 * p - 2`. -/
theorem small_strong_endpoint {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h512 : p < 512) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2 := by
  have _ : p.Prime := hp
  by_cases h : p < 7
  · exact endpoint_of_mem (p := p) (a := 5) (b := 7) (q := 7) (by omega) h
      (by norm_num) (by omega) (by omega)
  have h7 : 7 ≤ p := by omega
  by_cases h : p < 9
  · exact endpoint_of_mem (p := p) (a := 7) (b := 9) (q := 11) h7 h
      (by norm_num) (by omega) (by omega)
  have h9 : 9 ≤ p := by omega
  by_cases h : p < 11
  · exact endpoint_of_mem (p := p) (a := 9) (b := 11) (q := 13) h9 h
      (by norm_num) (by omega) (by omega)
  have h11 : 11 ≤ p := by omega
  by_cases h : p < 17
  · exact endpoint_of_mem (p := p) (a := 11) (b := 17) (q := 17) h11 h
      (by norm_num) (by omega) (by omega)
  have h17 : 17 ≤ p := by omega
  by_cases h : p < 19
  · exact endpoint_of_mem (p := p) (a := 17) (b := 19) (q := 19) h17 h
      (by norm_num) (by omega) (by omega)
  have h19 : 19 ≤ p := by omega
  by_cases h : p < 23
  · exact endpoint_of_mem (p := p) (a := 19) (b := 23) (q := 23) h19 h
      (by norm_num) (by omega) (by omega)
  have h23 : 23 ≤ p := by omega
  by_cases h : p < 33
  · exact endpoint_of_mem (p := p) (a := 23) (b := 33) (q := 37) h23 h
      (by norm_num) (by omega) (by omega)
  have h33 : 33 ≤ p := by omega
  by_cases h : p < 37
  · exact endpoint_of_mem (p := p) (a := 33) (b := 37) (q := 37) h33 h
      (by norm_num) (by omega) (by omega)
  have h37 : 37 ≤ p := by omega
  by_cases h : p < 65
  · exact endpoint_of_mem (p := p) (a := 37) (b := 65) (q := 67) h37 h
      (by norm_num) (by omega) (by omega)
  have h65 : 65 ≤ p := by omega
  by_cases h : p < 67
  · exact endpoint_of_mem (p := p) (a := 65) (b := 67) (q := 67) h65 h
      (by norm_num) (by omega) (by omega)
  have h67 : 67 ≤ p := by omega
  by_cases h : p < 129
  · exact endpoint_of_mem (p := p) (a := 67) (b := 129) (q := 131) h67 h
      (by norm_num) (by omega) (by omega)
  have h129 : 129 ≤ p := by omega
  by_cases h : p < 131
  · exact endpoint_of_mem (p := p) (a := 129) (b := 131) (q := 131) h129 h
      (by norm_num) (by omega) (by omega)
  have h131 : 131 ≤ p := by omega
  by_cases h : p < 257
  · exact endpoint_of_mem (p := p) (a := 131) (b := 257) (q := 257) h131 h
      (by norm_num) (by omega) (by omega)
  have h257 : 257 ≤ p := by omega
  by_cases h : p < 263
  · exact endpoint_of_mem (p := p) (a := 257) (b := 263) (q := 263) h257 h
      (by norm_num) (by omega) (by omega)
  have h263 : 263 ≤ p := by omega
  exact endpoint_of_mem (p := p) (a := 263) (b := 512) (q := 521) h263 h512
    (by norm_num) (by omega) (by omega)

open Real

theorem sharp_real_main_inequality {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x - 1) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x =>
    log x + log (2 * x - 1) + √(2 * x) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, (1 / 2 : ℝ) < x →
      0 < x * (2 * x - 1) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have h2x : 0 < 2 * x - 1 := by linarith
    have h2x' : 0 < 2 * x := by linarith
    have h7 := rpow_pos_of_pos h2x' (√(2 * x))
    have h8 := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (x / 3)
    positivity
  have hf : ∀ x, (1 / 2 : ℝ) < x →
      f x = log (x * (2 * x - 1) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have h2x : 0 < 2 * x - 1 := by linarith
    have h2x' : 0 < 2 * x := by linarith
    have h7 := rpow_pos_of_pos h2x' (√(2 * x))
    have h8 := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (x / 3)
    rw [log_div (by positivity) h8.ne', log_mul (by positivity) h7.ne',
      log_mul hxpos.ne' h2x.ne', log_rpow h2x', log_rpow (by norm_num : (0 : ℝ) < 4)]
    dsimp [f]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num) x_large
  have h : ConcaveOn ℝ (Set.Ioi (1 / 2 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi (1 / 2 : ℝ))
        · let g : ℝ →ᵃ[ℝ] ℝ := AffineMap.mk (fun x : ℝ => 2 * x - 1)
              ((2 : ℝ) • LinearMap.id) (by intro p v; simp; ring)
          have hlog_aff : ConcaveOn ℝ (Set.Ioi (1 / 2 : ℝ)) (fun x => log (2 * x - 1)) := by
            have hh := strictConcaveOn_log_Ioi.concaveOn.comp_affineMap g
            have hset : g ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (1 / 2 : ℝ) := by
              ext x
              simp only [Set.mem_preimage, Set.mem_Ioi, g, AffineMap.coe_mk]
              constructor <;> intro hx <;> linarith
            rw [hset] at hh
            simpa [g, Function.comp_def, AffineMap.coe_mk] using hh
          exact hlog_aff
      · convert!
          ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
            ((2 : ℝ) • LinearMap.id)))
          using 1
        ext x
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul]
        rw [← mul_lt_mul_iff_right₀ (two_pos)]
        norm_num1
        rfl
    · apply ConvexOn.smul
      · refine div_nonneg (log_nonneg ?_) (by norm_num)
        norm_num1
      · exact convexOn_id (convex_Ioi (1 / 2 : ℝ))
  have hfx : f x ≤ 0 := by
    suffices ∃ x1 x2, (1 / 2 : ℝ) < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
      obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
      exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
    refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
    · have hsqrt : √(2 * 18 : ℝ) = 6 :=
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
      rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), hsqrt, one_le_div (by norm_num1)]
      norm_num1
    · have hsqrt : √(2 * 512 : ℝ) = 32 :=
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
      rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, hsqrt,
        div_le_one (by positivity)]
      -- 512*1023*1024^32 <= 4^(512/3)
      rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, rpow_natCast]
      have hL : 512 * (2 * 512 - 1) * (2 * 512) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (339 : ℕ) := by
        have h2 : (2 * 512 : ℝ) = 1024 := by norm_num1
        have h3 : (512 : ℝ) = 2 ^ 9 := by norm_num1
        rw [h2, h3, show (1024 : ℝ) = 2 ^ 10 by norm_num1]
        calc
          (2 : ℝ) ^ 9 * ((2 : ℝ) ^ 10 - 1) * ((2 : ℝ) ^ 10) ^ (32 : ℕ)
              ≤ (2 : ℝ) ^ 9 * (2 : ℝ) ^ 10 * ((2 : ℝ) ^ 10) ^ (32 : ℕ) := by
                gcongr
                norm_num1
          _ = (2 : ℝ) ^ 339 := by
                rw [← pow_mul, ← pow_add, ← pow_add]
      have hR : (2 : ℝ) ^ (339 : ℕ) ≤ (4 : ℝ) ^ ((512 : ℝ) / 3) := by
        rw [← rpow_natCast (x := (2 : ℝ)) (n := 339)]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num1]
        rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        norm_num1
      exact hL.trans hR
  rw [hf x (by linarith)] at hfx
  rw [log_nonpos_iff (hf' x (by linarith)).le] at hfx
  have hposden : 0 < (4 : ℝ) ^ (x / 3) := rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) _
  have hle1 : x * (2 * x - 1) * (2 * x) ^ √(2 * x) ≤ (4 : ℝ) ^ (x / 3) :=
    (div_le_one hposden).mp hfx
  calc
    x * (2 * x - 1) * (2 * x) ^ √(2 * x) * (4 : ℝ) ^ (2 * x / 3)
        ≤ (4 : ℝ) ^ (x / 3) * (4 : ℝ) ^ (2 * x / 3) := by gcongr
    _ = (4 : ℝ) ^ x := by
      rw [← rpow_add (by norm_num : (0:ℝ) < 4)]
      congr 1
      ring

theorem sharp_nat_main_inequality {n : ℕ} (hn : 512 ≤ n) :
    n * (2 * n - 1) * (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  have hn' : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hreal := sharp_real_main_inequality hn'
  have hcast : ((n * (2 * n - 1) * (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) : ℕ) : ℝ) =
      (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ)
        * (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  have hs : ((2 * n).sqrt : ℝ) ≤ √(2 * (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h := Nat.sqrt_le (2 * n)
    have h' : (2 * n).sqrt ^ 2 ≤ 2 * n := by simpa [pow_two] using h
    exact_mod_cast h'
  have hd : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have h := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    simpa using h
  have hA : 0 ≤ (n : ℝ) * (2 * (n : ℝ) - 1) := by
    apply mul_nonneg (by positivity)
    linarith
  have hbase : 1 ≤ 2 * (n : ℝ) := by linarith
  have hrpow : (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ) ≤
      (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hs
  have h4 : (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * (n : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hd
  have hB : 0 ≤ (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) :=
    Real.rpow_nonneg (by positivity) _
  have hC : 0 ≤ (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) :=
    Real.rpow_nonneg (by norm_num) _
  have hmid : (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ)
        * (4 : ℝ) ^ ((2 * n / 3 : ℕ) : ℝ) ≤
      (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ √(2 * (n : ℝ))
        * (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
    have h1 : (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ) ≤
        (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ √(2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow hA
    have h2 := mul_le_mul h1 h4 hC (mul_nonneg hA hB)
    simpa only [mul_assoc] using h2
  rw [← @Nat.cast_le ℝ]
  calc
    ((n * (2 * n - 1) * (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) : ℕ) : ℝ)
        = _ := hcast
    _ ≤ (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) ^ √(2 * (n : ℝ))
            * (4 : ℝ) ^ (2 * (n : ℝ) / 3) := hmid
    _ ≤ (4 : ℝ) ^ (n : ℝ) := by
          simpa [Real.rpow_natCast, Nat.cast_mul] using hreal
    _ = ((4 ^ n : ℕ) : ℝ) := by
          rw [Nat.cast_pow]; norm_num1; rw [Real.rpow_natCast]

theorem centralBinom_le_sharp (n : ℕ) (hn : 2 < n)
    (hno : ∀ q : ℕ, q.Prime → n < q → 2 * n - 2 < q) :
    n.centralBinom ≤ (2 * n - 1) * ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) := by
  have hn3 : 3 ≤ n := by omega
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  have hnotmem : 2 * n - 1 ∉ Finset.range (2 * n / 3 + 1) := by
    simp only [Finset.mem_range, not_lt]
    have hmod := Nat.div_add_mod (2 * n) 3
    have hmodlt := Nat.mod_lt (2 * n) (by norm_num : 0 < 3)
    omega
  have hfactor : ∏ x ∈ (Finset.range (2 * n / 3 + 1) ∪ {2 * n - 1}), f x = n.centralBinom := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    apply Finset.prod_subset
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by
          have := Nat.div_le_self (2 * n) 3
          omega))
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_range.mpr (by omega)
    · intro x hxrange hxU
      have hxrange' : x < 2 * n + 1 := Finset.mem_range.mp hxrange
      have hxnot : x ∉ Finset.range (2 * n / 3 + 1) := fun h => hxU (Finset.mem_union_left _ h)
      have hxne : x ≠ 2 * n - 1 := fun h => hxU (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
      by_cases hp : x.Prime
      · by_cases hle_n : x ≤ n
        · have hge : 2 * n / 3 + 1 ≤ x := by
            simp only [Finset.mem_range, not_lt] at hxnot
            omega
          have hmod := Nat.div_add_mod (2 * n) 3
          have hmodlt := Nat.mod_lt (2 * n) (by norm_num : 0 < 3)
          have h3 : 2 * n < 3 * x := by omega
          have hzero := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (n := n) hn hle_n h3
          simp [f, hzero]
        · have hgt : n < x := by omega
          have hge : 2 * n - 2 < x := hno x hp hgt
          have hxle : x ≤ 2 * n := by omega
          have hxeq : x = 2 * n := by omega
          subst hxeq
          have hdvd : 2 ∣ 2 * n := ⟨n, rfl⟩
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
          omega
      · simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom hp]
  have hUprod : ∏ x ∈ (Finset.range (2 * n / 3 + 1) ∪ {2 * n - 1}), f x =
      (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * f (2 * n - 1) := by
    rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hnotmem), Finset.prod_singleton]
  have hfactor' : (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * f (2 * n - 1) = n.centralBinom := by
    rw [← hUprod]; exact hfactor
  have hfilter : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  have hS_le : ∏ x ∈ S, f x ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ (2 * n).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (2 * n).sqrt).card = (2 * n).sqrt := by
        rw [Nat.card_Icc]; omega
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  have hsmall : ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤
      (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
    rw [← hfilter]; exact hS_le
  have hsingle : f (2 * n - 1) ≤ 2 * n - 1 := by
    by_cases hp : (2 * n - 1).Prime
    · have hsq : 2 * n < (2 * n - 1) ^ 2 := by
        let m := 2 * n - 1
        have hm : 2 * n = m + 1 := by omega
        have hm5 : 5 ≤ m := by omega
        change 2 * n < m ^ 2
        rw [hm]
        nlinarith [hm5, sq_nonneg (m - 2)]
      have hfac : n.centralBinom.factorization (2 * n - 1) ≤ 1 := by
        have h := Nat.factorization_choose_le_one (n := 2 * n) (k := n) (p := 2 * n - 1) hsq
        simpa [Nat.centralBinom] using h
      calc
        f (2 * n - 1) = (2 * n - 1) ^ n.centralBinom.factorization (2 * n - 1) := rfl
        _ ≤ (2 * n - 1) ^ 1 := Nat.pow_le_pow_right (by omega) hfac
        _ = 2 * n - 1 := pow_one _
    · have hz := Nat.factorization_eq_zero_of_not_prime n.centralBinom hp
      simp [f, hz]
      omega
  calc
    n.centralBinom = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * f (2 * n - 1) := hfactor'.symm
    _ ≤ ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) * (2 * n - 1) :=
        mul_le_mul hsmall hsingle (Nat.zero_le _) (Nat.zero_le _)
    _ = (2 * n - 1) * ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) := by ring

/-- Sharpened Bertrand for `p ≥ 512`, from the central binomial bound and
the sharpened main inequality. -/
theorem strong_endpoint_of_ge_512 (p : ℕ) (hp : p.Prime) (h512 : 512 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2 := by
  by_contra h
  have hno : ∀ q : ℕ, q.Prime → p < q → 2 * p - 2 < q := by
    intro q hq hpq
    by_contra hle
    exact h ⟨q, hq, hpq, by omega⟩
  have _ := hp
  have hlow := Nat.four_pow_lt_mul_centralBinom p (by omega)
  have hsharp := centralBinom_le_sharp p (by omega) hno
  have hmain := sharp_nat_main_inequality h512
  have hmul : p * p.centralBinom ≤ 4 ^ p := by
    calc
      p * p.centralBinom
          ≤ p * ((2 * p - 1) * ((2 * p) ^ (2 * p).sqrt * 4 ^ (2 * p / 3))) :=
            Nat.mul_le_mul_left p hsharp
      _ = p * (2 * p - 1) * (2 * p) ^ (2 * p).sqrt * 4 ^ (2 * p / 3) := by ring
      _ ≤ 4 ^ p := hmain
  omega

/-- Sharpened Bertrand: for every prime `p ≥ 5` there is a prime in `(p, 2p - 2]`. -/
theorem strong_endpoint (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2 := by
  rcases lt_or_ge p 512 with hlt | hge
  · exact small_strong_endpoint hp h5 hlt
  · exact strong_endpoint_of_ge_512 p hp hge




/-! Prototype reduction of `H2` for OEIS A374464:
uniform bounds on active prime factors and their exponents imply `H2`. -/

end OMA.R_oeis_a374464_R1

namespace OMA.R_oeis_a374464_R1_H2_R1

open OMA.S_oeis_a374464 (S nextPrime oddPart A003961)
open OMA.R_oeis_a374464_R1
  (H2 oddPart_dvd prime_lt_nextPrime nextPrime_prime nextPrime_inj)


private lemma nextPrime_le_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    nextPrime p ≤ q := by
  unfold nextPrime
  have hcount : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
    have hpeq : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime (p + 1) := by
      rw [Nat.count_succ, if_pos hp]
    rw [hpeq]
    exact Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hlt)
  calc
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
          Nat.nth_monotone Nat.infinite_setOfPred_prime hcount
    _ = q := Nat.nth_count hq

private lemma oddPart_le_half_of_even {m : ℕ} (hm0 : m ≠ 0) (hm : 2 ∣ m) :
    oddPart m ≤ m / 2 := by
  have hfac : 1 ≤ m.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hm0).mp hm
  have hpad : 1 ≤ padicValNat 2 m := by
    simpa only [Nat.factorization_def m Nat.prime_two] using hfac
  have hpow : 2 ≤ 2 ^ padicValNat 2 m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ padicValNat 2 m := Nat.pow_le_pow_right (by norm_num) hpad
  calc
    oddPart m = m / 2 ^ padicValNat 2 m := rfl
    _ ≤ m / 2 := Nat.div_le_div_left hpow (by norm_num : 0 < 2)

private lemma oddPart_nextPrime_add_one_lt
    {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    oddPart (nextPrime q + 1) < q := by
  obtain ⟨r, hr, hqr, hrle⟩ :=
    OMA.R_oeis_a374464_R1.strong_endpoint q hq h5
  have hnext : nextPrime q ≤ r := nextPrime_le_of_prime_lt hq hr hqr
  have hnextle : nextPrime q ≤ 2 * q - 2 := hnext.trans hrle
  have hq_lt : q < nextPrime q := prime_lt_nextPrime hq
  have hq2 : 2 ≤ q := hq.two_le
  have hqp : (nextPrime q).Prime := nextPrime_prime q
  have hne2 : nextPrime q ≠ 2 := by omega
  have hodd : Odd (nextPrime q) := hqp.odd_of_ne_two hne2
  have h2dvd : 2 ∣ nextPrime q + 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hm0 : nextPrime q + 1 ≠ 0 := by omega
  have hhalf := oddPart_le_half_of_even hm0 h2dvd
  have hdiv : (nextPrime q + 1) / 2 ≤ q - 1 := by
    rw [Nat.div_le_iff_le_mul (by norm_num : 0 < 2)]
    omega
  have hlt : q - 1 < q := Nat.sub_lt (by omega) (by norm_num)
  exact lt_of_le_of_lt (hhalf.trans hdiv) hlt

private lemma sigma_one_prime_eq_add_one {q : ℕ} (hq : q.Prime) :
    ArithmeticFunction.sigma 1 q = q + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := q) (i := 1) hq
  simpa using h

private lemma sigma_one_prime_pow_le_sq (q a : ℕ) :
    ArithmeticFunction.sigma 1 (q ^ a) ≤ (q ^ a) ^ 2 := by
  simpa using ArithmeticFunction.sigma_le_pow_succ 1 (q ^ a)

private lemma active_prime_exists {n : ℕ} (hn0 : n ≠ 0) (hnsq : ¬ Squarefree n) :
    ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
  by_contra h
  apply hnsq
  rw [Nat.squarefree_iff_factorization_le_one hn0]
  intro p
  by_contra hp2
  have hpge : 2 ≤ n.factorization p := by omega
  have hpne0 : n.factorization p ≠ 0 := by omega
  have hpdiv : p ∣ n := Nat.dvd_of_factorization_pos hpne0
  have hpprime : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime n hnp] at hpne0
    exact hpne0 rfl
  exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hpprime, hpdiv, hn0⟩, hpge⟩

private lemma oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by
  rw [oddPart]
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd)
    (pow_pos (by norm_num) _)

private lemma nextPrime_two : nextPrime 2 = 3 := by
  have hq := nextPrime_prime 2
  have hgt := prime_lt_nextPrime (by norm_num : Nat.Prime 2)
  have hle : nextPrime 2 ≤ 3 :=
    nextPrime_le_of_prime_lt (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3)
      (by norm_num)
  interval_cases h : nextPrime 2 <;> norm_num at hq hgt ⊢

private lemma nextPrime_three : nextPrime 3 = 5 := by
  have hq := nextPrime_prime 3
  have hgt := prime_lt_nextPrime (by norm_num : Nat.Prime 3)
  have hle : nextPrime 3 ≤ 5 :=
    nextPrime_le_of_prime_lt (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5)
      (by norm_num)
  have hne4 : nextPrime 3 ≠ 4 := by
    intro h4
    rw [h4] at hq
    norm_num at hq
  omega

/-- Uniform bound on prime factors occurring with exponent at least two. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n ∈ S, ¬ Squarefree n → ∀ p ∈ n.primeFactors,
    2 ≤ n.factorization p → p ≤ K

/-- Uniform bound on exponents at least two. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n ∈ S, ¬ Squarefree n → ∀ p ∈ n.primeFactors,
    2 ≤ n.factorization p → n.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_oeis_a374464_R1.H2 := by
  intro hK hE
  rcases hK with ⟨K, hK⟩
  rcases hE with ⟨E, hE⟩
  refine ⟨max 25 (max K ((2 * K + 2) ^ (4 * E + 4))), ?_⟩
  intro n hn hnsq p hp
  classical
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.1
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨q, hqfact⟩ := active_prime_exists hn0 hnsq
    refine ⟨q, ?_⟩
    have hqprime : q.Prime := by
      by_contra hnp
      have := Nat.factorization_eq_zero_of_not_prime n hnp
      omega
    have hqpos : n.factorization q ≠ 0 := by omega
    have hqdiv : q ∣ n := Nat.dvd_of_factorization_pos hqpos
    exact Nat.mem_primeFactors.mpr ⟨hqprime, hqdiv, hn0⟩
  let P := n.primeFactors.max' hne
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ q ∈ n.primeFactors, q ≤ P := fun q hq => Finset.le_max' _ q hq
  have hpP : p ≤ P := hmax p hp
  let B := max 25 (max K ((2 * K + 2) ^ (4 * E + 4)))
  have hPB : P ≤ B := by
    by_contra hnot
    have hPBlt : B < P := by omega
    have hB25 : 25 ≤ B := le_max_left _ _
    have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hPmem
    have hP25 : 25 < P := lt_of_le_of_lt hB25 hPBlt
    have hPne2 : P ≠ 2 := by omega
    have hPodd : Odd P := hPprime.odd_of_ne_two hPne2
    have hPnot2 : ¬ 2 ∣ P := by
      intro h2
      have hP2 : P = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hPprime).mp h2).symm
      omega
    have hPgt0 : 0 < P := hPprime.pos
    have haPpos : 1 ≤ n.factorization P := by
      have hd : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
      exact hPprime.factorization_pos_of_dvd hn0 hd
    have haP_not_ge2 : ¬ 2 ≤ n.factorization P := by
      intro ha2
      have hleK := hK n hn hnsq P hPmem ha2
      have hKB : K ≤ B := le_trans (le_max_left K _) (le_max_right 25 _)
      have : P ≤ B := hleK.trans hKB
      omega
    have haP1 : n.factorization P = 1 := by omega
    have hPdivN : P ∣ n := Nat.dvd_of_mem_primeFactors hPmem
    have hPdivOpN : P ∣ oddPart n := by
      simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
        Nat.dvd_ordCompl_of_dvd_not_dvd hPdivN hPnot2
    have hPeq := hn.2
    have hPdivOpSig : P ∣ oddPart (ArithmeticFunction.sigma 1 (A003961 n)) := by
      rw [← hPeq]
      exact hPdivOpN
    have hPdivSig : P ∣ ArithmeticFunction.sigma 1 (A003961 n) :=
      hPdivOpSig.trans (oddPart_dvd _)
    have hprod : ArithmeticFunction.sigma 1 (A003961 n) =
        ∏ q ∈ n.primeFactors,
          ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q) := by
      unfold A003961
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
      intro q hq r hr hqr
      apply Nat.Coprime.pow
      apply (Nat.coprime_primes (nextPrime_prime q) (nextPrime_prime r)).mpr
      intro heq
      exact hqr (nextPrime_inj (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hr) heq)
    have hPdivProd : P ∣ ∏ q ∈ n.primeFactors,
        ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q) := by
      rw [← hprod]
      exact hPdivSig
    obtain ⟨q, hqmem, hqdivSig⟩ :=
      (hPprime.prime.dvd_finsetProd_iff
        (fun q => ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q))).mp hPdivProd
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqleP : q ≤ P := hmax q hqmem
    have hPdivOPSig : P ∣ oddPart
        (ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q)) := by
      have hnot2 : ¬ 2 ∣ P := hPnot2
      simpa only [oddPart, Nat.factorization_def _ Nat.prime_two] using
        Nat.dvd_ordCompl_of_dvd_not_dvd hqdivSig hnot2
    have haq := n.factorization q
    have haqpos : 1 ≤ n.factorization q := by
      have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
      exact hqprime.factorization_pos_of_dvd hn0 hd
    by_cases haq1 : n.factorization q = 1
    · have hsig : ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q)
          = nextPrime q + 1 := by
        rw [haq1, pow_one]
        exact sigma_one_prime_eq_add_one (nextPrime_prime q)
      rw [hsig] at hPdivOPSig
      have hqcases : q = 2 ∨ q = 3 ∨ 5 ≤ q := by
        have hq2 := hqprime.two_le
        have hqne4 : q ≠ 4 := by
          intro h4
          rw [h4] at hqprime
          norm_num at hqprime
        omega
      rcases hqcases with rfl | rfl | hq5
      · rw [nextPrime_two] at hPdivOPSig
        have hPdiv4 : P ∣ oddPart 4 := by simpa using hPdivOPSig
        have hhalf : oddPart 4 ≤ 2 := by
          simpa using oddPart_le_half_of_even (m := 4) (by norm_num) (by norm_num)
        have hle := Nat.le_of_dvd (oddPart_pos (by norm_num)) hPdiv4
        omega
      · rw [nextPrime_three] at hPdivOPSig
        have hPdiv6 : P ∣ oddPart 6 := by simpa using hPdivOPSig
        have hhalf : oddPart 6 ≤ 3 := by
          simpa using oddPart_le_half_of_even (m := 6) (by norm_num) (by norm_num)
        have hle := Nat.le_of_dvd (oddPart_pos (by norm_num)) hPdiv6
        omega
      · have hlt := oddPart_nextPrime_add_one_lt hqprime hq5
        have hle := Nat.le_of_dvd (oddPart_pos (by omega)) hPdivOPSig
        omega
    · have haq2 : 2 ≤ n.factorization q := by omega
      have hqK : q ≤ K := hK n hn hnsq q hqmem haq2
      have hqE : n.factorization q ≤ E := hE n hn hnsq q hqmem haq2
      obtain ⟨r, hr, hqr, hrle⟩ :=
        Nat.exists_prime_lt_and_le_two_mul q hqprime.ne_zero
      have hqnext_le : nextPrime q ≤ 2 * K := by
        have h1 : nextPrime q ≤ r := nextPrime_le_of_prime_lt hqprime hr hqr
        omega
      have hm_le : (nextPrime q) ^ n.factorization q ≤ (2 * K + 2) ^ (2 * E + 2) := by
        calc
          (nextPrime q) ^ n.factorization q ≤ (2 * K + 2) ^ n.factorization q :=
            Nat.pow_le_pow_left (by omega) _
          _ ≤ (2 * K + 2) ^ (2 * E + 2) := by
            apply Nat.pow_le_pow_right
            · omega
            · omega
      have hsigle : ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q)
          ≤ B := by
        have hsq := sigma_one_prime_pow_le_sq (nextPrime q) (n.factorization q)
        have hpow : ((nextPrime q) ^ n.factorization q) ^ 2 =
            ((nextPrime q) ^ n.factorization q) * ((nextPrime q) ^ n.factorization q) := by ring
        have hsquare_le : ((nextPrime q) ^ n.factorization q) ^ 2
            ≤ ((2 * K + 2) ^ (2 * E + 2)) ^ 2 := by
          exact Nat.pow_le_pow_left hm_le 2
        have hsquare_eq : ((2 * K + 2) ^ (2 * E + 2)) ^ 2 =
            (2 * K + 2) ^ (4 * E + 4) := by
          rw [← pow_mul]
          ring_nf
        have hBge : (2 * K + 2) ^ (4 * E + 4) ≤ B :=
          le_trans (le_max_right K _) (le_max_right 25 _)
        exact hsq.trans (hsquare_le.trans (by rw [hsquare_eq]; exact hBge))
      have hPdivSig2 : P ∣ ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q) :=
        hPdivOPSig.trans (oddPart_dvd _)
      have hle := Nat.le_of_dvd
        (ArithmeticFunction.sigma_pos 1 ((nextPrime q) ^ n.factorization q)
          (pow_ne_zero _ (nextPrime_prime q).ne_zero)) hPdivSig2
      have hop_le_sig : oddPart (ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q))
          ≤ ArithmeticFunction.sigma 1 ((nextPrime q) ^ n.factorization q) := by
        apply Nat.le_of_dvd
        · exact ArithmeticFunction.sigma_pos 1 ((nextPrime q) ^ n.factorization q)
            (pow_ne_zero _ (nextPrime_prime q).ne_zero)
        · exact oddPart_dvd _
      omega
  exact hpP.trans hPB

end OMA.R_oeis_a374464_R1_H2_R1
