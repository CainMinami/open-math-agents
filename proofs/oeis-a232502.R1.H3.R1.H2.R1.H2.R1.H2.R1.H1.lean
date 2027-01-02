import OMAReductions.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a232502.R1.H3.R1.H2.R1.H2.R1.H1
-- by @tharunekam: https://github.com/lefttosolve2/open-math-agents/pull/407029

/-!
For every n with 640 < n <= 1280 this file gives an explicit k with
0 < k, 2k < n and 2 * prime (n - k) + prime k prime.  Primality is checked
with a gcd against the product of the primes up to 149 (all numbers are
<= 20900), and prime counts up to 10499 are certified in blocks of 100.
The 640 witnesses are listed in sixteen blocks of 40 rows.
-/

open OMA.S_oeis_a232502

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private def L : ℕ := 1492182350939279320058875736615841068547583863326864530410

private lemma L_eq : L = smallPrimes.prod := by decide

private lemma smallPrimes_spec (q : ℕ) (hq : q ≤ 149) :
    (q ∈ smallPrimes ↔ q.Prime) := by
  interval_cases q <;> decide

private lemma smallPrimes_all_le : ∀ q ∈ smallPrimes, q ≤ 149 := by
  have h : smallPrimes.all (fun q => decide (q ≤ 149)) = true := by decide
  intro q hq
  have h' := (List.all_eq_true.mp h) q hq
  simpa using h'

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, hd => by
    simp at hd
    exact absurd hd hq.ne_one
  | r :: rs, hall, hd => by
    rw [List.prod_cons] at hd
    have hr : r.Prime := hall r (List.mem_cons.mpr (Or.inl rfl))
    rcases hq.dvd_mul.mp hd with hqr | hqrs
    · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (mem_of_prime_dvd_prod hq
        (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))) hqrs))

private def isPrimeB (p : ℕ) : Bool :=
  if p ≤ 149 then decide (p ∈ smallPrimes)
  else decide (2 ≤ p ∧ p ≤ 20900) && decide (Nat.gcd p L = 1)

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 20900) : isPrimeB p = true ↔ p.Prime := by
  unfold isPrimeB
  by_cases h149 : p ≤ 149
  · rw [if_pos h149]
    simp only [decide_eq_true_eq]
    exact smallPrimes_spec p h149
  · rw [if_neg h149]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h2, _⟩, hgcd⟩
      by_contra hnp
      have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : p.minFac ≤ 149 := by
        by_contra hgt
        have h150 : 150 ≤ p.minFac := by omega
        have hsq2 : 150 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h150 2
        omega
      have hmem : p.minFac ∈ smallPrimes :=
        (smallPrimes_spec p.minFac hm_le).mpr hm_prime
      have hdvdL : p.minFac ∣ L := by
        rw [L_eq]
        exact List.dvd_prod hmem
      have hdvdG : p.minFac ∣ Nat.gcd p L := Nat.dvd_gcd hm_dvd hdvdL
      rw [hgcd] at hdvdG
      have h1 : p.minFac = 1 := Nat.dvd_one.mp hdvdG
      have h2' := hm_prime.two_le
      omega
    · intro hprime
      refine ⟨⟨hprime.two_le, hp⟩, ?_⟩
      have hndvd : ¬ p ∣ L := by
        intro hdvd
        have hdvd' : p ∣ smallPrimes.prod := by rw [← L_eq]; exact hdvd
        have hall : ∀ r ∈ smallPrimes, r.Prime :=
          fun r hr => (smallPrimes_spec r (smallPrimes_all_le r hr)).mp hr
        have hmem := mem_of_prime_dvd_prod hprime hall hdvd'
        have hle := smallPrimes_all_le p hmem
        omega
      by_contra hne
      have hdvd_p : Nat.gcd p L ∣ p := Nat.gcd_dvd_left p L
      rcases hprime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp1
      · exact hne h1
      · have : p ∣ L := by
          rw [← hp1]
          exact Nat.gcd_dvd_right p L
        exact hndvd this

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 20900) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeB := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega),
        Nat.count_succ]
    by_cases hp : isPrimeB lo = true
    · have hpr : lo.Prime := (isPrimeB_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeB_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeB = c)
    (hhi : lo + len ≤ 20900) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by
  rw [count_add_eq lo len hhi, hc]

private lemma pc_0 : (List.range' 0 100).countP isPrimeB = 25 := by decide

private lemma pc_1 : (List.range' 100 100).countP isPrimeB = 21 := by decide

private lemma pc_2 : (List.range' 200 100).countP isPrimeB = 16 := by decide

private lemma pc_3 : (List.range' 300 100).countP isPrimeB = 16 := by decide

private lemma pc_4 : (List.range' 400 100).countP isPrimeB = 17 := by decide

private lemma pc_5 : (List.range' 500 100).countP isPrimeB = 14 := by decide

private lemma pc_6 : (List.range' 600 100).countP isPrimeB = 16 := by decide

private lemma pc_7 : (List.range' 700 100).countP isPrimeB = 14 := by decide

private lemma pc_8 : (List.range' 800 100).countP isPrimeB = 15 := by decide

private lemma pc_9 : (List.range' 900 100).countP isPrimeB = 14 := by decide

private lemma pc_10 : (List.range' 1000 100).countP isPrimeB = 16 := by decide

private lemma pc_11 : (List.range' 1100 100).countP isPrimeB = 12 := by decide

private lemma pc_12 : (List.range' 1200 100).countP isPrimeB = 15 := by decide

private lemma pc_13 : (List.range' 1300 100).countP isPrimeB = 11 := by decide

private lemma pc_14 : (List.range' 1400 100).countP isPrimeB = 17 := by decide

private lemma pc_15 : (List.range' 1500 100).countP isPrimeB = 12 := by decide

private lemma pc_16 : (List.range' 1600 100).countP isPrimeB = 15 := by decide

private lemma pc_17 : (List.range' 1700 100).countP isPrimeB = 12 := by decide

private lemma pc_18 : (List.range' 1800 100).countP isPrimeB = 12 := by decide

private lemma pc_19 : (List.range' 1900 100).countP isPrimeB = 13 := by decide

private lemma pc_20 : (List.range' 2000 100).countP isPrimeB = 14 := by decide

private lemma pc_21 : (List.range' 2100 100).countP isPrimeB = 10 := by decide

private lemma pc_22 : (List.range' 2200 100).countP isPrimeB = 15 := by decide

private lemma pc_23 : (List.range' 2300 100).countP isPrimeB = 15 := by decide

private lemma pc_24 : (List.range' 2400 100).countP isPrimeB = 10 := by decide

private lemma pc_25 : (List.range' 2500 100).countP isPrimeB = 11 := by decide

private lemma pc_26 : (List.range' 2600 100).countP isPrimeB = 15 := by decide

private lemma pc_27 : (List.range' 2700 100).countP isPrimeB = 14 := by decide

private lemma pc_28 : (List.range' 2800 100).countP isPrimeB = 12 := by decide

private lemma pc_29 : (List.range' 2900 100).countP isPrimeB = 11 := by decide

private lemma pc_30 : (List.range' 3000 100).countP isPrimeB = 12 := by decide

private lemma pc_31 : (List.range' 3100 100).countP isPrimeB = 10 := by decide

private lemma pc_32 : (List.range' 3200 100).countP isPrimeB = 11 := by decide

private lemma pc_33 : (List.range' 3300 100).countP isPrimeB = 15 := by decide

private lemma pc_34 : (List.range' 3400 100).countP isPrimeB = 11 := by decide

private lemma pc_35 : (List.range' 3500 100).countP isPrimeB = 14 := by decide

private lemma pc_36 : (List.range' 3600 100).countP isPrimeB = 13 := by decide

private lemma pc_37 : (List.range' 3700 100).countP isPrimeB = 12 := by decide

private lemma pc_38 : (List.range' 3800 100).countP isPrimeB = 11 := by decide

private lemma pc_39 : (List.range' 3900 100).countP isPrimeB = 11 := by decide

private lemma pc_40 : (List.range' 4000 100).countP isPrimeB = 15 := by decide

private lemma pc_41 : (List.range' 4100 100).countP isPrimeB = 9 := by decide

private lemma pc_42 : (List.range' 4200 100).countP isPrimeB = 16 := by decide

private lemma pc_43 : (List.range' 4300 100).countP isPrimeB = 9 := by decide

private lemma pc_44 : (List.range' 4400 100).countP isPrimeB = 11 := by decide

private lemma pc_45 : (List.range' 4500 100).countP isPrimeB = 12 := by decide

private lemma pc_46 : (List.range' 4600 100).countP isPrimeB = 12 := by decide

private lemma pc_47 : (List.range' 4700 100).countP isPrimeB = 12 := by decide

private lemma pc_48 : (List.range' 4800 100).countP isPrimeB = 8 := by decide

private lemma pc_49 : (List.range' 4900 100).countP isPrimeB = 15 := by decide

private lemma pc_50 : (List.range' 5000 100).countP isPrimeB = 12 := by decide

private lemma pc_51 : (List.range' 5100 100).countP isPrimeB = 11 := by decide

private lemma pc_52 : (List.range' 5200 100).countP isPrimeB = 10 := by decide

private lemma pc_53 : (List.range' 5300 100).countP isPrimeB = 10 := by decide

private lemma pc_54 : (List.range' 5400 100).countP isPrimeB = 13 := by decide

private lemma pc_55 : (List.range' 5500 100).countP isPrimeB = 13 := by decide

private lemma pc_56 : (List.range' 5600 100).countP isPrimeB = 12 := by decide

private lemma pc_57 : (List.range' 5700 100).countP isPrimeB = 10 := by decide

private lemma pc_58 : (List.range' 5800 100).countP isPrimeB = 16 := by decide

private lemma pc_59 : (List.range' 5900 100).countP isPrimeB = 7 := by decide

private lemma pc_60 : (List.range' 6000 100).countP isPrimeB = 12 := by decide

private lemma pc_61 : (List.range' 6100 100).countP isPrimeB = 11 := by decide

private lemma pc_62 : (List.range' 6200 100).countP isPrimeB = 13 := by decide

private lemma pc_63 : (List.range' 6300 100).countP isPrimeB = 15 := by decide

private lemma pc_64 : (List.range' 6400 100).countP isPrimeB = 8 := by decide

private lemma pc_65 : (List.range' 6500 100).countP isPrimeB = 11 := by decide

private lemma pc_66 : (List.range' 6600 100).countP isPrimeB = 10 := by decide

private lemma pc_67 : (List.range' 6700 100).countP isPrimeB = 12 := by decide

private lemma pc_68 : (List.range' 6800 100).countP isPrimeB = 12 := by decide

private lemma pc_69 : (List.range' 6900 100).countP isPrimeB = 13 := by decide

private lemma pc_70 : (List.range' 7000 100).countP isPrimeB = 9 := by decide

private lemma pc_71 : (List.range' 7100 100).countP isPrimeB = 10 := by decide

private lemma pc_72 : (List.range' 7200 100).countP isPrimeB = 11 := by decide

private lemma pc_73 : (List.range' 7300 100).countP isPrimeB = 9 := by decide

private lemma pc_74 : (List.range' 7400 100).countP isPrimeB = 11 := by decide

private lemma pc_75 : (List.range' 7500 100).countP isPrimeB = 15 := by decide

private lemma pc_76 : (List.range' 7600 100).countP isPrimeB = 12 := by decide

private lemma pc_77 : (List.range' 7700 100).countP isPrimeB = 10 := by decide

private lemma pc_78 : (List.range' 7800 100).countP isPrimeB = 10 := by decide

private lemma pc_79 : (List.range' 7900 100).countP isPrimeB = 10 := by decide

private lemma pc_80 : (List.range' 8000 100).countP isPrimeB = 11 := by decide

private lemma pc_81 : (List.range' 8100 100).countP isPrimeB = 10 := by decide

private lemma pc_82 : (List.range' 8200 100).countP isPrimeB = 14 := by decide

private lemma pc_83 : (List.range' 8300 100).countP isPrimeB = 9 := by decide

private lemma pc_84 : (List.range' 8400 100).countP isPrimeB = 8 := by decide

private lemma pc_85 : (List.range' 8500 100).countP isPrimeB = 12 := by decide

private lemma pc_86 : (List.range' 8600 100).countP isPrimeB = 13 := by decide

private lemma pc_87 : (List.range' 8700 100).countP isPrimeB = 11 := by decide

private lemma pc_88 : (List.range' 8800 100).countP isPrimeB = 13 := by decide

private lemma pc_89 : (List.range' 8900 100).countP isPrimeB = 9 := by decide

private lemma pc_90 : (List.range' 9000 100).countP isPrimeB = 11 := by decide

private lemma pc_91 : (List.range' 9100 100).countP isPrimeB = 12 := by decide

private lemma pc_92 : (List.range' 9200 100).countP isPrimeB = 11 := by decide

private lemma pc_93 : (List.range' 9300 100).countP isPrimeB = 11 := by decide

private lemma pc_94 : (List.range' 9400 100).countP isPrimeB = 15 := by decide

private lemma pc_95 : (List.range' 9500 100).countP isPrimeB = 7 := by decide

private lemma pc_96 : (List.range' 9600 100).countP isPrimeB = 13 := by decide

private lemma pc_97 : (List.range' 9700 100).countP isPrimeB = 11 := by decide

private lemma pc_98 : (List.range' 9800 100).countP isPrimeB = 12 := by decide

private lemma pc_99 : (List.range' 9900 100).countP isPrimeB = 9 := by decide

private lemma pc_100 : (List.range' 10000 100).countP isPrimeB = 11 := by decide

private lemma pc_101 : (List.range' 10100 100).countP isPrimeB = 12 := by decide

private lemma pc_102 : (List.range' 10200 100).countP isPrimeB = 10 := by decide

private lemma pc_103 : (List.range' 10300 100).countP isPrimeB = 12 := by decide

private lemma count_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime

private lemma count_100 : Nat.count Nat.Prime 100 = 25 := by rw [step_pc 0 100 25 pc_0 (by omega), count_0]

private lemma count_200 : Nat.count Nat.Prime 200 = 46 := by rw [step_pc 100 100 21 pc_1 (by omega), count_100]

private lemma count_300 : Nat.count Nat.Prime 300 = 62 := by rw [step_pc 200 100 16 pc_2 (by omega), count_200]

private lemma count_400 : Nat.count Nat.Prime 400 = 78 := by rw [step_pc 300 100 16 pc_3 (by omega), count_300]

private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by rw [step_pc 400 100 17 pc_4 (by omega), count_400]

private lemma count_600 : Nat.count Nat.Prime 600 = 109 := by rw [step_pc 500 100 14 pc_5 (by omega), count_500]

private lemma count_700 : Nat.count Nat.Prime 700 = 125 := by rw [step_pc 600 100 16 pc_6 (by omega), count_600]

private lemma count_800 : Nat.count Nat.Prime 800 = 139 := by rw [step_pc 700 100 14 pc_7 (by omega), count_700]

private lemma count_900 : Nat.count Nat.Prime 900 = 154 := by rw [step_pc 800 100 15 pc_8 (by omega), count_800]

private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by rw [step_pc 900 100 14 pc_9 (by omega), count_900]

private lemma count_1100 : Nat.count Nat.Prime 1100 = 184 := by rw [step_pc 1000 100 16 pc_10 (by omega), count_1000]

private lemma count_1200 : Nat.count Nat.Prime 1200 = 196 := by rw [step_pc 1100 100 12 pc_11 (by omega), count_1100]

private lemma count_1300 : Nat.count Nat.Prime 1300 = 211 := by rw [step_pc 1200 100 15 pc_12 (by omega), count_1200]

private lemma count_1400 : Nat.count Nat.Prime 1400 = 222 := by rw [step_pc 1300 100 11 pc_13 (by omega), count_1300]

private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by rw [step_pc 1400 100 17 pc_14 (by omega), count_1400]

private lemma count_1600 : Nat.count Nat.Prime 1600 = 251 := by rw [step_pc 1500 100 12 pc_15 (by omega), count_1500]

private lemma count_1700 : Nat.count Nat.Prime 1700 = 266 := by rw [step_pc 1600 100 15 pc_16 (by omega), count_1600]

private lemma count_1800 : Nat.count Nat.Prime 1800 = 278 := by rw [step_pc 1700 100 12 pc_17 (by omega), count_1700]

private lemma count_1900 : Nat.count Nat.Prime 1900 = 290 := by rw [step_pc 1800 100 12 pc_18 (by omega), count_1800]

private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by rw [step_pc 1900 100 13 pc_19 (by omega), count_1900]

private lemma count_2100 : Nat.count Nat.Prime 2100 = 317 := by rw [step_pc 2000 100 14 pc_20 (by omega), count_2000]

private lemma count_2200 : Nat.count Nat.Prime 2200 = 327 := by rw [step_pc 2100 100 10 pc_21 (by omega), count_2100]

private lemma count_2300 : Nat.count Nat.Prime 2300 = 342 := by rw [step_pc 2200 100 15 pc_22 (by omega), count_2200]

private lemma count_2400 : Nat.count Nat.Prime 2400 = 357 := by rw [step_pc 2300 100 15 pc_23 (by omega), count_2300]

private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by rw [step_pc 2400 100 10 pc_24 (by omega), count_2400]

private lemma count_2600 : Nat.count Nat.Prime 2600 = 378 := by rw [step_pc 2500 100 11 pc_25 (by omega), count_2500]

private lemma count_2700 : Nat.count Nat.Prime 2700 = 393 := by rw [step_pc 2600 100 15 pc_26 (by omega), count_2600]

private lemma count_2800 : Nat.count Nat.Prime 2800 = 407 := by rw [step_pc 2700 100 14 pc_27 (by omega), count_2700]

private lemma count_2900 : Nat.count Nat.Prime 2900 = 419 := by rw [step_pc 2800 100 12 pc_28 (by omega), count_2800]

private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by rw [step_pc 2900 100 11 pc_29 (by omega), count_2900]

private lemma count_3100 : Nat.count Nat.Prime 3100 = 442 := by rw [step_pc 3000 100 12 pc_30 (by omega), count_3000]

private lemma count_3200 : Nat.count Nat.Prime 3200 = 452 := by rw [step_pc 3100 100 10 pc_31 (by omega), count_3100]

private lemma count_3300 : Nat.count Nat.Prime 3300 = 463 := by rw [step_pc 3200 100 11 pc_32 (by omega), count_3200]

private lemma count_3400 : Nat.count Nat.Prime 3400 = 478 := by rw [step_pc 3300 100 15 pc_33 (by omega), count_3300]

private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by rw [step_pc 3400 100 11 pc_34 (by omega), count_3400]

private lemma count_3600 : Nat.count Nat.Prime 3600 = 503 := by rw [step_pc 3500 100 14 pc_35 (by omega), count_3500]

private lemma count_3700 : Nat.count Nat.Prime 3700 = 516 := by rw [step_pc 3600 100 13 pc_36 (by omega), count_3600]

private lemma count_3800 : Nat.count Nat.Prime 3800 = 528 := by rw [step_pc 3700 100 12 pc_37 (by omega), count_3700]

private lemma count_3900 : Nat.count Nat.Prime 3900 = 539 := by rw [step_pc 3800 100 11 pc_38 (by omega), count_3800]

private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by rw [step_pc 3900 100 11 pc_39 (by omega), count_3900]

private lemma count_4100 : Nat.count Nat.Prime 4100 = 565 := by rw [step_pc 4000 100 15 pc_40 (by omega), count_4000]

private lemma count_4200 : Nat.count Nat.Prime 4200 = 574 := by rw [step_pc 4100 100 9 pc_41 (by omega), count_4100]

private lemma count_4300 : Nat.count Nat.Prime 4300 = 590 := by rw [step_pc 4200 100 16 pc_42 (by omega), count_4200]

private lemma count_4400 : Nat.count Nat.Prime 4400 = 599 := by rw [step_pc 4300 100 9 pc_43 (by omega), count_4300]

private lemma count_4500 : Nat.count Nat.Prime 4500 = 610 := by rw [step_pc 4400 100 11 pc_44 (by omega), count_4400]

private lemma count_4600 : Nat.count Nat.Prime 4600 = 622 := by rw [step_pc 4500 100 12 pc_45 (by omega), count_4500]

private lemma count_4700 : Nat.count Nat.Prime 4700 = 634 := by rw [step_pc 4600 100 12 pc_46 (by omega), count_4600]

private lemma count_4800 : Nat.count Nat.Prime 4800 = 646 := by rw [step_pc 4700 100 12 pc_47 (by omega), count_4700]

private lemma count_4900 : Nat.count Nat.Prime 4900 = 654 := by rw [step_pc 4800 100 8 pc_48 (by omega), count_4800]

private lemma count_5000 : Nat.count Nat.Prime 5000 = 669 := by rw [step_pc 4900 100 15 pc_49 (by omega), count_4900]

private lemma count_5100 : Nat.count Nat.Prime 5100 = 681 := by rw [step_pc 5000 100 12 pc_50 (by omega), count_5000]

private lemma count_5200 : Nat.count Nat.Prime 5200 = 692 := by rw [step_pc 5100 100 11 pc_51 (by omega), count_5100]

private lemma count_5300 : Nat.count Nat.Prime 5300 = 702 := by rw [step_pc 5200 100 10 pc_52 (by omega), count_5200]

private lemma count_5400 : Nat.count Nat.Prime 5400 = 712 := by rw [step_pc 5300 100 10 pc_53 (by omega), count_5300]

private lemma count_5500 : Nat.count Nat.Prime 5500 = 725 := by rw [step_pc 5400 100 13 pc_54 (by omega), count_5400]

private lemma count_5600 : Nat.count Nat.Prime 5600 = 738 := by rw [step_pc 5500 100 13 pc_55 (by omega), count_5500]

private lemma count_5700 : Nat.count Nat.Prime 5700 = 750 := by rw [step_pc 5600 100 12 pc_56 (by omega), count_5600]

private lemma count_5800 : Nat.count Nat.Prime 5800 = 760 := by rw [step_pc 5700 100 10 pc_57 (by omega), count_5700]

private lemma count_5900 : Nat.count Nat.Prime 5900 = 776 := by rw [step_pc 5800 100 16 pc_58 (by omega), count_5800]

private lemma count_6000 : Nat.count Nat.Prime 6000 = 783 := by rw [step_pc 5900 100 7 pc_59 (by omega), count_5900]

private lemma count_6100 : Nat.count Nat.Prime 6100 = 795 := by rw [step_pc 6000 100 12 pc_60 (by omega), count_6000]

private lemma count_6200 : Nat.count Nat.Prime 6200 = 806 := by rw [step_pc 6100 100 11 pc_61 (by omega), count_6100]

private lemma count_6300 : Nat.count Nat.Prime 6300 = 819 := by rw [step_pc 6200 100 13 pc_62 (by omega), count_6200]

private lemma count_6400 : Nat.count Nat.Prime 6400 = 834 := by rw [step_pc 6300 100 15 pc_63 (by omega), count_6300]

private lemma count_6500 : Nat.count Nat.Prime 6500 = 842 := by rw [step_pc 6400 100 8 pc_64 (by omega), count_6400]

private lemma count_6600 : Nat.count Nat.Prime 6600 = 853 := by rw [step_pc 6500 100 11 pc_65 (by omega), count_6500]

private lemma count_6700 : Nat.count Nat.Prime 6700 = 863 := by rw [step_pc 6600 100 10 pc_66 (by omega), count_6600]

private lemma count_6800 : Nat.count Nat.Prime 6800 = 875 := by rw [step_pc 6700 100 12 pc_67 (by omega), count_6700]

private lemma count_6900 : Nat.count Nat.Prime 6900 = 887 := by rw [step_pc 6800 100 12 pc_68 (by omega), count_6800]

private lemma count_7000 : Nat.count Nat.Prime 7000 = 900 := by rw [step_pc 6900 100 13 pc_69 (by omega), count_6900]

private lemma count_7100 : Nat.count Nat.Prime 7100 = 909 := by rw [step_pc 7000 100 9 pc_70 (by omega), count_7000]

private lemma count_7200 : Nat.count Nat.Prime 7200 = 919 := by rw [step_pc 7100 100 10 pc_71 (by omega), count_7100]

private lemma count_7300 : Nat.count Nat.Prime 7300 = 930 := by rw [step_pc 7200 100 11 pc_72 (by omega), count_7200]

private lemma count_7400 : Nat.count Nat.Prime 7400 = 939 := by rw [step_pc 7300 100 9 pc_73 (by omega), count_7300]

private lemma count_7500 : Nat.count Nat.Prime 7500 = 950 := by rw [step_pc 7400 100 11 pc_74 (by omega), count_7400]

private lemma count_7600 : Nat.count Nat.Prime 7600 = 965 := by rw [step_pc 7500 100 15 pc_75 (by omega), count_7500]

private lemma count_7700 : Nat.count Nat.Prime 7700 = 977 := by rw [step_pc 7600 100 12 pc_76 (by omega), count_7600]

private lemma count_7800 : Nat.count Nat.Prime 7800 = 987 := by rw [step_pc 7700 100 10 pc_77 (by omega), count_7700]

private lemma count_7900 : Nat.count Nat.Prime 7900 = 997 := by rw [step_pc 7800 100 10 pc_78 (by omega), count_7800]

private lemma count_8000 : Nat.count Nat.Prime 8000 = 1007 := by rw [step_pc 7900 100 10 pc_79 (by omega), count_7900]

private lemma count_8100 : Nat.count Nat.Prime 8100 = 1018 := by rw [step_pc 8000 100 11 pc_80 (by omega), count_8000]

private lemma count_8200 : Nat.count Nat.Prime 8200 = 1028 := by rw [step_pc 8100 100 10 pc_81 (by omega), count_8100]

private lemma count_8300 : Nat.count Nat.Prime 8300 = 1042 := by rw [step_pc 8200 100 14 pc_82 (by omega), count_8200]

private lemma count_8400 : Nat.count Nat.Prime 8400 = 1051 := by rw [step_pc 8300 100 9 pc_83 (by omega), count_8300]

private lemma count_8500 : Nat.count Nat.Prime 8500 = 1059 := by rw [step_pc 8400 100 8 pc_84 (by omega), count_8400]

private lemma count_8600 : Nat.count Nat.Prime 8600 = 1071 := by rw [step_pc 8500 100 12 pc_85 (by omega), count_8500]

private lemma count_8700 : Nat.count Nat.Prime 8700 = 1084 := by rw [step_pc 8600 100 13 pc_86 (by omega), count_8600]

private lemma count_8800 : Nat.count Nat.Prime 8800 = 1095 := by rw [step_pc 8700 100 11 pc_87 (by omega), count_8700]

private lemma count_8900 : Nat.count Nat.Prime 8900 = 1108 := by rw [step_pc 8800 100 13 pc_88 (by omega), count_8800]

private lemma count_9000 : Nat.count Nat.Prime 9000 = 1117 := by rw [step_pc 8900 100 9 pc_89 (by omega), count_8900]

private lemma count_9100 : Nat.count Nat.Prime 9100 = 1128 := by rw [step_pc 9000 100 11 pc_90 (by omega), count_9000]

private lemma count_9200 : Nat.count Nat.Prime 9200 = 1140 := by rw [step_pc 9100 100 12 pc_91 (by omega), count_9100]

private lemma count_9300 : Nat.count Nat.Prime 9300 = 1151 := by rw [step_pc 9200 100 11 pc_92 (by omega), count_9200]

private lemma count_9400 : Nat.count Nat.Prime 9400 = 1162 := by rw [step_pc 9300 100 11 pc_93 (by omega), count_9300]

private lemma count_9500 : Nat.count Nat.Prime 9500 = 1177 := by rw [step_pc 9400 100 15 pc_94 (by omega), count_9400]

private lemma count_9600 : Nat.count Nat.Prime 9600 = 1184 := by rw [step_pc 9500 100 7 pc_95 (by omega), count_9500]

private lemma count_9700 : Nat.count Nat.Prime 9700 = 1197 := by rw [step_pc 9600 100 13 pc_96 (by omega), count_9600]

private lemma count_9800 : Nat.count Nat.Prime 9800 = 1208 := by rw [step_pc 9700 100 11 pc_97 (by omega), count_9700]

private lemma count_9900 : Nat.count Nat.Prime 9900 = 1220 := by rw [step_pc 9800 100 12 pc_98 (by omega), count_9800]

private lemma count_10000 : Nat.count Nat.Prime 10000 = 1229 := by rw [step_pc 9900 100 9 pc_99 (by omega), count_9900]

private lemma count_10100 : Nat.count Nat.Prime 10100 = 1240 := by rw [step_pc 10000 100 11 pc_100 (by omega), count_10000]

private lemma count_10200 : Nat.count Nat.Prime 10200 = 1252 := by rw [step_pc 10100 100 12 pc_101 (by omega), count_10100]

private lemma count_10300 : Nat.count Nat.Prime 10300 = 1262 := by rw [step_pc 10200 100 10 pc_102 (by omega), count_10200]

private lemma count_10400 : Nat.count Nat.Prime 10400 = 1274 := by rw [step_pc 10300 100 12 pc_103 (by omega), count_10300]


private def blks : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407, 419, 430, 442, 452, 463, 478, 489, 503, 516, 528, 539, 550, 565, 574, 590, 599, 610, 622, 634, 646, 654, 669, 681, 692, 702, 712, 725, 738, 750, 760, 776, 783, 795, 806, 819, 834, 842, 853, 863, 875, 887, 900, 909, 919, 930, 939, 950, 965, 977, 987, 997, 1007, 1018, 1028, 1042, 1051, 1059, 1071, 1084, 1095, 1108, 1117, 1128, 1140, 1151, 1162, 1177, 1184, 1197, 1208, 1220, 1229, 1240, 1252, 1262, 1274]


private lemma count_blk (b : ℕ) (hb : b ≤ 104) :
    Nat.count Nat.Prime (100 * b) = blks.getD b 0 := by
  interval_cases b

  · exact count_0

  · exact count_100

  · exact count_200

  · exact count_300

  · exact count_400

  · exact count_500

  · exact count_600

  · exact count_700

  · exact count_800

  · exact count_900

  · exact count_1000

  · exact count_1100

  · exact count_1200

  · exact count_1300

  · exact count_1400

  · exact count_1500

  · exact count_1600

  · exact count_1700

  · exact count_1800

  · exact count_1900

  · exact count_2000

  · exact count_2100

  · exact count_2200

  · exact count_2300

  · exact count_2400

  · exact count_2500

  · exact count_2600

  · exact count_2700

  · exact count_2800

  · exact count_2900

  · exact count_3000

  · exact count_3100

  · exact count_3200

  · exact count_3300

  · exact count_3400

  · exact count_3500

  · exact count_3600

  · exact count_3700

  · exact count_3800

  · exact count_3900

  · exact count_4000

  · exact count_4100

  · exact count_4200

  · exact count_4300

  · exact count_4400

  · exact count_4500

  · exact count_4600

  · exact count_4700

  · exact count_4800

  · exact count_4900

  · exact count_5000

  · exact count_5100

  · exact count_5200

  · exact count_5300

  · exact count_5400

  · exact count_5500

  · exact count_5600

  · exact count_5700

  · exact count_5800

  · exact count_5900

  · exact count_6000

  · exact count_6100

  · exact count_6200

  · exact count_6300

  · exact count_6400

  · exact count_6500

  · exact count_6600

  · exact count_6700

  · exact count_6800

  · exact count_6900

  · exact count_7000

  · exact count_7100

  · exact count_7200

  · exact count_7300

  · exact count_7400

  · exact count_7500

  · exact count_7600

  · exact count_7700

  · exact count_7800

  · exact count_7900

  · exact count_8000

  · exact count_8100

  · exact count_8200

  · exact count_8300

  · exact count_8400

  · exact count_8500

  · exact count_8600

  · exact count_8700

  · exact count_8800

  · exact count_8900

  · exact count_9000

  · exact count_9100

  · exact count_9200

  · exact count_9300

  · exact count_9400

  · exact count_9500

  · exact count_9600

  · exact count_9700

  · exact count_9800

  · exact count_9900

  · exact count_10000

  · exact count_10100

  · exact count_10200

  · exact count_10300

  · exact count_10400


private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeB
  else (List.range' lo 50).countP isPrimeB + (List.range' (lo + 50) (r - 50)).countP isPrimeB

private lemma countP50_eq (lo r : ℕ) :
    countP50 lo r = (List.range' lo r).countP isPrimeB := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def checkEntry (n k p1 p2 : ℕ) : Bool :=
  decide (0 < k ∧ 2 * k < n ∧ p1 ≤ 10499 ∧ p2 ≤ 200 ∧ 2 * p1 + p2 ≤ 20900) &&
  isPrimeB p1 && isPrimeB p2 && isPrimeB (2 * p1 + p2) &&
  decide (blks.getD (p1 / 100) 0 + countP50 (100 * (p1 / 100)) (p1 % 100) = n - k - 1) &&
  decide (blks.getD (p2 / 100) 0 + countP50 (100 * (p2 / 100)) (p2 % 100) = k - 1)

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, k, p1, p2) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n k p1 p2 && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', k, p1, p2⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]
        unfold checkEntry at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨⟨hk0, h2k, hp1_le, hp2_le, hq_le⟩, hp1b⟩, hp2b⟩, hqb⟩, hc1⟩, hc2⟩ := hw
        have hp1 : p1.Prime := (isPrimeB_iff (by omega)).mp hp1b
        have hp2 : p2.Prime := (isPrimeB_iff (by omega)).mp hp2b
        have hq : (2 * p1 + p2).Prime := (isPrimeB_iff hq_le).mp hqb
        have hcnt1 : Nat.count Nat.Prime p1 = n' - k - 1 := by
          have hb_le : p1 / 100 ≤ 104 := by omega
          have hadd := count_add_eq (100 * (p1 / 100)) (p1 % 100) (by omega)
          rw [show 100 * (p1 / 100) + p1 % 100 = p1 by omega, count_blk (p1 / 100) hb_le, ← countP50_eq, hc1] at hadd
          exact hadd
        have hcnt2 : Nat.count Nat.Prime p2 = k - 1 := by
          have hb_le : p2 / 100 ≤ 104 := by omega
          have hadd := count_add_eq (100 * (p2 / 100)) (p2 % 100) (by omega)
          rw [show 100 * (p2 / 100) + p2 % 100 = p2 by omega, count_blk (p2 / 100) hb_le, ← countP50_eq, hc2] at hadd
          exact hadd
        have hpr1 : prime (n' - k) = p1 := by
          change Nat.nth Nat.Prime (n' - k - 1) = p1
          rw [← hcnt1]; exact Nat.nth_count hp1
        have hpr2 : prime k = p2 := by
          change Nat.nth Nat.Prime (k - 1) = p2
          rw [← hcnt2]; exact Nat.nth_count hp2
        exact ⟨k, hk0, h2k, by rw [hpr1, hpr2]; exact hq⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ) := [(641,3,4729,5), (642,13,4651,41), (643,2,4759,3), (644,7,4723,17), (645,6,4733,13), (646,11,4703,31), (647,11,4721,31), (648,2,4799,3), (649,6,4787,13), (650,2,4813,3), (651,3,4813,5), (652,5,4801,11), (653,9,4789,23), (654,7,4801,17), (655,7,4813,17), (656,2,4889,3), (657,7,4831,17), (658,3,4903,5), (659,6,4877,13), (660,5,4903,11), (661,5,4909,11), (662,3,4933,5), (663,6,4919,13), (664,9,4903,23), (665,3,4951,5), (666,6,4937,13), (667,2,4969,3), (668,2,4973,3), (669,13,4909,41), (670,5,4969,11), (671,16,4903,53), (672,2,5003,3), (673,12,4943,37), (674,5,4999,11), (675,10,4969,29), (676,18,4931,61), (677,9,4993,23), (678,25,4877,97), (679,7,5011,17), (680,17,4957,59)]

private lemma chk0 : checkChunk tbl0 641 40 = true := by decide

private def tbl1 : List (ℕ × ℕ × ℕ × ℕ) := [(681,3,5077,5), (682,2,5087,3), (683,4,5081,7), (684,4,5087,7), (685,12,5021,37), (686,9,5059,23), (687,6,5099,13), (688,3,5119,5), (689,15,5023,47), (690,2,5167,3), (691,4,5153,7), (692,12,5087,37), (693,10,5107,29), (694,8,5147,19), (695,3,5197,5), (696,2,5227,3), (697,3,5227,5), (698,5,5209,11), (699,2,5237,3), (700,14,5147,43), (701,5,5233,11), (702,4,5261,7), (703,6,5237,13), (704,2,5297,3), (705,6,5273,13), (706,4,5297,7), (707,4,5303,7), (708,3,5323,5), (709,15,5227,47), (710,5,5323,11), (711,11,5279,31), (712,4,5351,7), (713,2,5393,3), (714,4,5387,7), (715,23,5197,83), (716,23,5209,83), (717,2,5417,3), (718,13,5323,41), (719,5,5413,11), (720,3,5431,5)]

private lemma chk1 : checkChunk tbl1 681 40 = true := by decide

private def tbl2 : List (ℕ × ℕ × ℕ × ℕ) := [(721,6,5417,13), (722,2,5443,3), (723,3,5443,5), (724,3,5449,5), (725,2,5477,3), (726,4,5471,7), (727,7,5443,17), (728,10,5437,29), (729,4,5483,7), (730,13,5431,41), (731,6,5483,13), (732,15,5431,47), (733,2,5527,3), (734,3,5527,5), (735,2,5557,3), (736,3,5557,5), (737,3,5563,5), (738,2,5573,3), (739,29,5387,109), (740,5,5569,11), (741,10,5527,29), (742,3,5623,5), (743,9,5563,23), (744,3,5641,5), (745,3,5647,5), (746,26,5443,101), (747,2,5657,3), (748,2,5659,3), (749,4,5657,7), (750,2,5683,3), (751,5,5659,11), (752,3,5689,5), (753,6,5669,13), (754,4,5693,7), (755,2,5717,3), (756,6,5693,13), (757,12,5657,37), (758,2,5743,3), (759,3,5743,5), (760,3,5749,5)]

private lemma chk2 : checkChunk tbl2 721 40 = true := by decide

private def tbl3 : List (ℕ × ℕ × ℕ × ℕ) := [(761,5,5743,11), (762,12,5693,37), (763,3,5791,5), (764,2,5807,3), (765,5,5791,11), (766,4,5807,7), (767,2,5827,3), (768,2,5839,3), (769,2,5843,3), (770,2,5849,3), (771,5,5839,11), (772,2,5857,3), (773,3,5857,5), (774,9,5827,23), (775,9,5839,23), (776,3,5869,5), (777,7,5857,17), (778,11,5843,31), (779,10,5851,29), (780,4,5897,7), (781,4,5903,7), (782,6,5897,13), (783,2,5953,3), (784,8,5897,19), (785,6,5927,13), (786,4,5981,7), (787,4,5987,7), (788,7,5953,17), (789,6,5987,13), (790,8,5981,19), (791,2,6047,3), (792,2,6053,3), (793,4,6047,7), (794,2,6073,3), (795,2,6079,3), (796,3,6079,5), (797,5,6073,11), (798,18,5939,61), (799,7,6073,17), (800,9,6067,23)]

private lemma chk3 : checkChunk tbl3 761 40 = true := by decide

private def tbl4 : List (ℕ × ℕ × ℕ × ℕ) := [(801,10,6067,29), (802,2,6133,3), (803,2,6143,3), (804,14,6053,43), (805,2,6163,3), (806,28,5923,107), (807,8,6131,19), (808,2,6199,3), (809,2,6203,3), (810,7,6163,17), (811,2,6217,3), (812,17,6091,59), (813,5,6211,11), (814,2,6247,3), (815,2,6257,3), (816,7,6217,17), (817,2,6269,3), (818,9,6217,23), (819,3,6271,5), (820,2,6287,3), (821,2,6299,3), (822,12,6221,37), (823,17,6199,59), (824,2,6317,3), (825,5,6301,11), (826,4,6317,7), (827,4,6323,7), (828,2,6343,3), (829,6,6323,13), (830,2,6359,3), (831,4,6353,7), (832,11,6311,31), (833,3,6367,5), (834,9,6337,23), (835,2,6389,3), (836,5,6373,11), (837,3,6397,5), (838,7,6373,17), (839,6,6389,13), (840,5,6421,11)]

private lemma chk4 : checkChunk tbl4 801 40 = true := by decide

private def tbl5 : List (ℕ × ℕ × ℕ × ℕ) := [(841,2,6469,3), (842,13,6361,41), (843,6,6449,13), (844,3,6481,5), (845,7,6451,17), (846,5,6481,11), (847,3,6529,5), (848,3,6547,5), (849,2,6553,3), (850,4,6551,7), (851,14,6449,43), (852,12,6473,37), (853,3,6571,5), (854,3,6577,5), (855,6,6569,13), (856,2,6607,3), (857,2,6619,3), (858,7,6577,17), (859,2,6653,3), (860,5,6619,11), (861,4,6653,7), (862,3,6661,5), (863,7,6637,17), (864,2,6689,3), (865,9,6637,23), (866,7,6661,17), (867,14,6599,43), (868,2,6709,3), (869,2,6719,3), (870,2,6733,3), (871,2,6737,3), (872,8,6701,19), (873,5,6733,11), (874,13,6679,41), (875,6,6737,13), (876,3,6781,5), (877,16,6679,53), (878,3,6793,5), (879,2,6823,3), (880,4,6803,7)]

private lemma chk5 : checkChunk tbl5 841 40 = true := by decide

private def tbl6 : List (ℕ × ℕ × ℕ × ℕ) := [(881,11,6761,31), (882,2,6833,3), (883,10,6781,29), (884,3,6841,5), (885,2,6863,3), (886,4,6857,7), (887,34,6599,139), (888,9,6829,23), (889,10,6829,29), (890,6,6869,13), (891,10,6841,29), (892,7,6871,17), (893,4,6911,7), (894,2,6949,3), (895,2,6959,3), (896,14,6857,43), (897,6,6947,13), (898,11,6899,31), (899,5,6961,11), (900,15,6871,47), (901,9,6949,23), (902,2,6997,3), (903,3,6997,5), (904,2,7013,3), (905,4,7001,7), (906,2,7027,3), (907,2,7039,3), (908,3,7039,5), (909,6,7019,13), (910,27,6863,103), (911,3,7069,5), (912,11,7001,31), (913,2,7109,3), (914,10,7027,29), (915,10,7039,29), (916,4,7121,7), (917,8,7079,19), (918,2,7159,3), (919,3,7159,5), (920,16,7027,53)]

private lemma chk6 : checkChunk tbl6 881 40 = true := by decide

private def tbl7 : List (ℕ × ℕ × ℕ × ℕ) := [(921,2,7193,3), (922,11,7109,31), (923,3,7207,5), (924,6,7187,13), (925,3,7213,5), (926,2,7229,3), (927,5,7213,11), (928,2,7243,3), (929,9,7207,23), (930,12,7187,37), (931,9,7213,23), (932,9,7219,23), (933,7,7243,17), (934,2,7309,3), (935,4,7307,7), (936,13,7219,41), (937,2,7333,3), (938,4,7331,7), (939,8,7307,19), (940,2,7369,3), (941,14,7247,43), (942,5,7351,11), (943,3,7411,5), (944,2,7433,3), (945,14,7307,43), (946,12,7331,37), (947,10,7351,29), (948,2,7477,3), (949,24,7237,89), (950,5,7459,11), (951,4,7481,7), (952,3,7489,5), (953,2,7507,3), (954,18,7349,61), (955,10,7459,29), (956,2,7529,3), (957,2,7537,3), (958,7,7507,17), (959,25,7331,97), (960,2,7549,3)]

private lemma chk7 : checkChunk tbl7 921 40 = true := by decide

private def tbl8 : List (ℕ × ℕ × ℕ × ℕ) := [(961,2,7559,3), (962,7,7537,17), (963,2,7573,3), (964,8,7541,19), (965,6,7559,13), (966,4,7577,7), (967,4,7583,7), (968,3,7591,5), (969,2,7607,3), (970,5,7591,11), (971,5,7603,11), (972,2,7643,3), (973,6,7607,13), (974,5,7639,11), (975,2,7673,3), (976,6,7643,13), (977,2,7687,3), (978,10,7621,29), (979,2,7699,3), (980,20,7561,71), (981,9,7669,23), (982,3,7717,5), (983,3,7723,5), (984,8,7691,19), (985,4,7727,7), (986,3,7753,5), (987,5,7741,11), (988,2,7789,3), (989,3,7789,5), (990,6,7757,13), (991,2,7823,3), (992,2,7829,3), (993,16,7699,53), (994,6,7817,13), (995,2,7867,3), (996,2,7873,3), (997,19,7703,67), (998,2,7879,3), (999,4,7877,7), (1000,12,7817,37)]

private lemma chk8 : checkChunk tbl8 961 40 = true := by decide

private def tbl9 : List (ℕ × ℕ × ℕ × ℕ) := [(1001,2,7907,3), (1002,4,7901,7), (1003,8,7877,19), (1004,3,7927,5), (1005,2,7937,3), (1006,2,7949,3), (1007,4,7937,7), (1008,3,7951,5), (1009,6,7937,13), (1010,3,7993,5), (1011,5,7963,11), (1012,7,7951,17), (1013,17,7879,59), (1014,5,8011,11), (1015,3,8053,5), (1016,2,8069,3), (1017,6,8039,13), (1018,16,7933,53), (1019,8,8039,19), (1020,2,8093,3), (1021,15,7963,47), (1022,4,8093,7), (1023,36,7793,151), (1024,2,8123,3), (1025,20,7951,71), (1026,4,8123,7), (1027,4,8147,7), (1028,3,8167,5), (1029,2,8179,3), (1030,3,8179,5), (1031,2,8209,3), (1032,5,8179,11), (1033,16,8089,53), (1034,3,8221,5), (1035,10,8167,29), (1036,2,8237,3), (1037,13,8161,41), (1038,2,8263,3), (1039,4,8243,7), (1040,6,8237,13)]

private lemma chk9 : checkChunk tbl9 1001 40 = true := by decide

private def tbl10 : List (ℕ × ℕ × ℕ × ℕ) := [(1041,17,8161,59), (1042,4,8273,7), (1043,11,8231,31), (1044,14,8219,43), (1045,25,8111,97), (1046,9,8269,23), (1047,2,8329,3), (1048,5,8311,11), (1049,2,8363,3), (1050,2,8369,3), (1051,7,8317,17), (1052,3,8377,5), (1053,9,8317,23), (1054,12,8297,37), (1055,3,8419,5), (1056,6,8387,13), (1057,34,8147,139), (1058,2,8443,3), (1059,12,8363,37), (1060,6,8429,13), (1061,2,8467,3), (1062,7,8431,17), (1063,2,8513,3), (1064,22,8297,79), (1065,3,8521,5), (1066,2,8537,3), (1067,5,8521,11), (1068,8,8501,19), (1069,10,8467,29), (1070,4,8543,7), (1071,11,8501,31), (1072,3,8581,5), (1073,24,8377,89), (1074,3,8599,5), (1075,10,8539,29), (1076,2,8627,3), (1077,11,8543,31), (1078,5,8623,11), (1079,10,8581,29), (1080,3,8647,5)]

private lemma chk10 : checkChunk tbl10 1041 40 = true := by decide

private def tbl11 : List (ℕ × ℕ × ℕ × ℕ) := [(1081,2,8669,3), (1082,4,8663,7), (1083,3,8677,5), (1084,13,8599,41), (1085,2,8693,3), (1086,2,8699,3), (1087,2,8707,3), (1088,3,8707,5), (1089,3,8713,5), (1090,3,8719,5), (1091,2,8737,3), (1092,5,8719,11), (1093,2,8747,3), (1094,2,8753,3), (1095,9,8713,23), (1096,7,8737,17), (1097,2,8783,3), (1098,2,8803,3), (1099,4,8783,7), (1100,7,8761,17), (1101,6,8783,13), (1102,12,8741,37), (1103,6,8807,13), (1104,2,8839,3), (1105,3,8839,5), (1106,7,8821,17), (1107,2,8863,3), (1108,2,8867,3), (1109,11,8819,31), (1110,2,8893,3), (1111,3,8893,5), (1112,3,8923,5), (1113,3,8929,5), (1114,7,8887,17), (1115,25,8741,97), (1116,2,8963,3), (1117,4,8951,7), (1118,27,8747,103), (1119,9,8929,23), (1120,6,8963,13)]

private lemma chk11 : checkChunk tbl11 1081 40 = true := by decide

private def tbl12 : List (ℕ × ℕ × ℕ × ℕ) := [(1121,8,8951,19), (1122,10,8941,29), (1123,5,9001,11), (1124,2,9029,3), (1125,11,8963,31), (1126,2,9043,3), (1127,4,9041,7), (1128,2,9059,3), (1129,5,9043,11), (1130,8,9029,19), (1131,13,9001,41), (1132,3,9103,5), (1133,2,9127,3), (1134,2,9133,3), (1135,5,9109,11), (1136,7,9103,17), (1137,3,9151,5), (1138,9,9103,23), (1139,5,9151,11), (1140,4,9161,7), (1141,3,9181,5), (1142,2,9199,3), (1143,15,9091,47), (1144,8,9161,19), (1145,4,9203,7), (1146,2,9227,3), (1147,2,9239,3), (1148,4,9227,7), (1149,2,9257,3), (1150,10,9199,29), (1151,4,9257,7), (1152,19,9137,67), (1153,12,9203,37), (1154,24,9109,89), (1155,4,9293,7), (1156,14,9209,43), (1157,7,9283,17), (1158,3,9337,5), (1159,13,9241,41), (1160,2,9349,3)]

private lemma chk12 : checkChunk tbl12 1121 40 = true := by decide

private def tbl13 : List (ℕ × ℕ × ℕ × ℕ) := [(1161,18,9221,61), (1162,2,9377,3), (1163,4,9371,7), (1164,2,9397,3), (1165,22,9221,79), (1166,5,9391,11), (1167,11,9341,31), (1168,8,9377,19), (1169,16,9319,53), (1170,2,9433,3), (1171,4,9431,7), (1172,26,9241,101), (1173,7,9421,17), (1174,14,9377,43), (1175,17,9349,59), (1176,11,9419,31), (1177,18,9371,61), (1178,14,9413,43), (1179,6,9467,13), (1180,6,9473,13), (1181,4,9497,7), (1182,2,9533,3), (1183,2,9539,3), (1184,4,9533,7), (1185,8,9497,19), (1186,6,9533,13), (1187,11,9491,31), (1188,3,9601,5), (1189,3,9613,5), (1190,2,9623,3), (1191,5,9613,11), (1192,5,9619,11), (1193,2,9643,3), (1194,2,9649,3), (1195,5,9631,11), (1196,12,9587,37), (1197,5,9649,11), (1198,2,9689,3), (1199,13,9613,41), (1200,2,9719,3)]

private lemma chk13 : checkChunk tbl13 1161 40 = true := by decide

private def tbl14 : List (ℕ × ℕ × ℕ × ℕ) := [(1201,15,9613,47), (1202,2,9733,3), (1203,3,9733,5), (1204,2,9743,3), (1205,2,9749,3), (1206,5,9739,11), (1207,2,9769,3), (1208,3,9769,5), (1209,2,9787,3), (1210,9,9739,23), (1211,2,9803,3), (1212,8,9767,19), (1213,13,9733,41), (1214,2,9829,3), (1215,20,9679,71), (1216,2,9839,3), (1217,10,9787,29), (1218,2,9857,3), (1219,4,9851,7), (1220,23,9697,83), (1221,9,9829,23), (1222,2,9887,3), (1223,5,9871,11), (1224,5,9883,11), (1225,3,9907,5), (1226,2,9929,3), (1227,4,9923,7), (1228,3,9931,5), (1229,17,9829,59), (1230,2,9967,3), (1231,2,9973,3), (1232,10,9907,29), (1233,2,10009,3), (1234,3,10009,5), (1235,10,9931,29), (1236,5,10009,11), (1237,10,9949,29), (1238,4,10061,7), (1239,2,10079,3), (1240,23,9859,83)]

private lemma chk14 : checkChunk tbl14 1201 40 = true := by decide

private def tbl15 : List (ℕ × ℕ × ℕ × ℕ) := [(1241,5,10069,11), (1242,2,10099,3), (1243,10,10039,29), (1244,15,9973,47), (1245,2,10133,3), (1246,8,10091,19), (1247,5,10111,11), (1248,3,10141,5), (1249,14,10067,43), (1250,3,10159,5), (1251,2,10169,3), (1252,2,10177,3), (1253,3,10177,5), (1254,2,10193,3), (1255,4,10181,7), (1256,4,10193,7), (1257,8,10169,19), (1258,6,10193,13), (1259,2,10253,3), (1260,2,10259,3), (1261,8,10211,19), (1262,6,10247,13), (1263,2,10273,3), (1264,3,10273,5), (1265,11,10223,31), (1266,7,10267,17), (1267,3,10303,5), (1268,7,10273,17), (1269,10,10267,29), (1270,15,10243,47), (1271,6,10313,13), (1272,18,10223,61), (1273,2,10357,3), (1274,3,10357,5), (1275,3,10369,5), (1276,15,10273,47), (1277,2,10427,3), (1278,7,10357,17), (1279,5,10399,11), (1280,18,10289,61)]

private lemma chk15 : checkChunk tbl15 1241 40 = true := by decide


theorem OMA.solution : OMA.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hn641 : 641 ≤ n := by omega
  have hn1280 : n < 1281 := by omega
  by_cases h0 : n < 681
  · exact exists_of_checkChunk tbl0 641 40 chk0 n hn641 h0
  by_cases h1 : n < 721
  · exact exists_of_checkChunk tbl1 681 40 chk1 n (by omega) h1
  by_cases h2 : n < 761
  · exact exists_of_checkChunk tbl2 721 40 chk2 n (by omega) h2
  by_cases h3 : n < 801
  · exact exists_of_checkChunk tbl3 761 40 chk3 n (by omega) h3
  by_cases h4 : n < 841
  · exact exists_of_checkChunk tbl4 801 40 chk4 n (by omega) h4
  by_cases h5 : n < 881
  · exact exists_of_checkChunk tbl5 841 40 chk5 n (by omega) h5
  by_cases h6 : n < 921
  · exact exists_of_checkChunk tbl6 881 40 chk6 n (by omega) h6
  by_cases h7 : n < 961
  · exact exists_of_checkChunk tbl7 921 40 chk7 n (by omega) h7
  by_cases h8 : n < 1001
  · exact exists_of_checkChunk tbl8 961 40 chk8 n (by omega) h8
  by_cases h9 : n < 1041
  · exact exists_of_checkChunk tbl9 1001 40 chk9 n (by omega) h9
  by_cases h10 : n < 1081
  · exact exists_of_checkChunk tbl10 1041 40 chk10 n (by omega) h10
  by_cases h11 : n < 1121
  · exact exists_of_checkChunk tbl11 1081 40 chk11 n (by omega) h11
  by_cases h12 : n < 1161
  · exact exists_of_checkChunk tbl12 1121 40 chk12 n (by omega) h12
  by_cases h13 : n < 1201
  · exact exists_of_checkChunk tbl13 1161 40 chk13 n (by omega) h13
  by_cases h14 : n < 1241
  · exact exists_of_checkChunk tbl14 1201 40 chk14 n (by omega) h14
  exact exists_of_checkChunk tbl15 1241 40 chk15 n (by omega) hn1280
