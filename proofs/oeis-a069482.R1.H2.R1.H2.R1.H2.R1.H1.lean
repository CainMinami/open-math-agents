import OMAReductions.R_oeis_a069482_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For every m with 90 < m ≤ 180 an explicit n ≤ 4322 is given with
sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = m.
The nth primes come from blockwise prime counts `Nat.count Nat.Prime (100 * j)`;
the primality test `isPrimeB p` for p ≤ 82562 is: p is coprime to the product PP of
the primes ≤ 283, or p ≤ 283 and p in the literal list `smallPrimes` (a composite
p < 82563 has a prime factor ≤ 287, hence ≤ 283).  `sopfr` is evaluated from an
explicit factor list (`Nat.primeFactorsList_unique`).  All finite facts are kernel
`decide`, and no kernel `decide` ever runs `Nat.Prime` on a number above 17
(that recurses too deep), only `Nat.gcd`, comparisons and list membership.
-/

open OMA.S_oeis_a069482

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private def PP : ℕ := 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970

private lemma PP_eq : PP = smallPrimes.prod := by decide

private def smallPrimes2 : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private lemma smallPrimes_le : ∀ q ∈ smallPrimes, q ≤ 283 := by
  have h : smallPrimes.all (fun q => decide (q ≤ 283)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma smallPrimes_ge : ∀ q ∈ smallPrimes, 2 ≤ q := by
  have h : smallPrimes.all (fun q => decide (2 ≤ q)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma smallPrimes2_dvd : ∀ p ∈ smallPrimes2, p ∣ 510510 := by
  have h : smallPrimes2.all (fun p => decide (510510 % p = 0)) = true := by decide
  intro p hp
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp h p hp))

private lemma smallPrimes2_prime : ∀ p ∈ smallPrimes2, p.Prime := by
  have h : smallPrimes2.all (fun p => decide p.Prime) = true := by decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private lemma smallPrimes2_mem : ∀ p ∈ smallPrimes2, p ∈ smallPrimes := by
  have h : smallPrimes2.all (fun p => decide (p ∈ smallPrimes)) = true := by decide
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private lemma prime_of_gcd510510 {q : ℕ} (h2 : 2 ≤ q) (hlt : q < 289)
    (hg : Nat.gcd q 510510 = 1) : q.Prime := by
  by_contra hq
  have hq' : (Nat.minFac q).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac q ∣ q := Nat.minFac_dvd q
  have hsq : Nat.minFac q ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq
  have hle : Nat.minFac q ≤ 17 := by
    by_contra hcon
    have h18 : 18 ≤ Nat.minFac q := by omega
    have h1 : 18 ^ 2 ≤ Nat.minFac q ^ 2 := Nat.pow_le_pow_left h18 2
    have h2' : (18 : ℕ) ^ 2 = 324 := by norm_num
    omega
  have hchk : (List.range' 0 18).all (fun r => decide (r.Prime → r ∈ smallPrimes2)) = true :=
    by decide
  have hrmem : Nat.minFac q ∈ List.range' 0 18 := by
    rw [List.mem_range'_1]; omega
  have hmem : Nat.minFac q ∈ smallPrimes2 :=
    of_decide_eq_true (List.all_eq_true.mp hchk _ hrmem) hq'
  have h1 : Nat.minFac q ∣ Nat.gcd q 510510 :=
    Nat.dvd_gcd hdvd (smallPrimes2_dvd _ hmem)
  rw [hg] at h1
  have hle1 : Nat.minFac q ≤ 1 := Nat.le_of_dvd (by decide) h1
  have := hq'.two_le
  omega

private lemma smallPrimes_prime : ∀ q ∈ smallPrimes, q.Prime := by
  have h : smallPrimes.all (fun q =>
      decide ((q ≤ 17 ∧ q.Prime) ∨ (17 < q ∧ Nat.gcd q 510510 = 1))) = true := by decide
  intro q hq
  have hq' : (q ≤ 17 ∧ q.Prime) ∨ (17 < q ∧ Nat.gcd q 510510 = 1) :=
    of_decide_eq_true (List.all_eq_true.mp h q hq)
  rcases hq' with ⟨hle, hpr⟩ | ⟨hgt, hg⟩
  · exact hpr
  · exact prime_of_gcd510510 (smallPrimes_ge q hq) (by have := smallPrimes_le q hq; omega) hg

private lemma small_or_factor_1 : ∀ q ∈ List.range' 2 72,
    q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0 := by
  have h : (List.range' 2 72).all (fun q =>
      decide (q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma small_or_factor_2 : ∀ q ∈ List.range' 74 72,
    q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0 := by
  have h : (List.range' 74 72).all (fun q =>
      decide (q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma small_or_factor_3 : ∀ q ∈ List.range' 146 72,
    q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0 := by
  have h : (List.range' 146 72).all (fun q =>
      decide (q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma small_or_factor_4 : ∀ q ∈ List.range' 218 70,
    q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0 := by
  have h : (List.range' 218 70).all (fun q =>
      decide (q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0)) = true := by decide
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

private lemma mem_smallPrimes_of_prime {q : ℕ} (h2 : 2 ≤ q) (h287 : q ≤ 287) (hq : q.Prime) :
    q ∈ smallPrimes := by
  by_contra hnot
  have h : q ∈ smallPrimes ∨ ∃ p ∈ smallPrimes2, q % p = 0 := by
    by_cases h1 : q ≤ 73
    · exact small_or_factor_1 q (by rw [List.mem_range'_1]; omega)
    · by_cases h2' : q ≤ 145
      · exact small_or_factor_2 q (by rw [List.mem_range'_1]; omega)
      · by_cases h3 : q ≤ 217
        · exact small_or_factor_3 q (by rw [List.mem_range'_1]; omega)
        · exact small_or_factor_4 q (by rw [List.mem_range'_1]; omega)
  rcases h with hmem | ⟨p, hp2, hpmod⟩
  · exact hnot hmem
  · have hpP : p.Prime := smallPrimes2_prime p hp2
    have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hpmod
    have hpne : p ≠ q := by
      intro hpq
      exact hnot (hpq ▸ smallPrimes2_mem p hp2)
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hpe
    · exact hpP.ne_one h1
    · exact hpne hpe

private theorem prime_mem_of_dvd_prod : ∀ (L : List ℕ) (q : ℕ), q.Prime →
    (∀ x ∈ L, x.Prime) → q ∣ L.prod → q ∈ L
  | [], q, hq, _, hd => by
    simp only [List.prod_nil] at hd
    have := Nat.le_of_dvd (by decide) hd
    have := hq.two_le
    omega
  | a :: t, q, hq, hpr, hd => by
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hpr a (by simp))).mp h with h1 | h2
      · have := hq.two_le; omega
      · simp [h2]
    · exact List.mem_cons_of_mem a (prime_mem_of_dvd_prod t q hq (fun x hx => hpr x (by simp [hx])) h)

private theorem isP_gcd {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 82563) (hg : Nat.gcd p PP = 1) :
    p.Prime := by
  by_contra hp
  have hpos : 0 < p := by omega
  have hq : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac p ∣ p := Nat.minFac_dvd p
  have hsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self hpos hp
  have hmem : Nat.minFac p ∈ smallPrimes := by
    have h287 : Nat.minFac p ≤ 287 := by
      by_contra hcon
      have h288 : 288 ≤ Nat.minFac p := by omega
      have h1 : 288 ^ 2 ≤ Nat.minFac p ^ 2 := Nat.pow_le_pow_left h288 2
      have h2' : (288 : ℕ) ^ 2 = 82944 := by norm_num
      omega
    exact mem_smallPrimes_of_prime hq.two_le h287 hq
  have hdPP : Nat.minFac p ∣ PP := by
    have h := List.dvd_prod hmem
    rwa [← PP_eq] at h
  have hdg : Nat.minFac p ∣ Nat.gcd p PP := Nat.dvd_gcd hdvd hdPP
  rw [hg] at hdg
  have hle1 : Nat.minFac p ≤ 1 := Nat.le_of_dvd (by decide) hdg
  have := hq.two_le
  omega

private def isPrimeB (p : ℕ) : Bool :=
  (Nat.ble 2 p && Nat.blt p 82563 && Nat.beq (Nat.gcd p PP) 1) ||
    (Nat.ble p 283 && decide (p ∈ smallPrimes))

private lemma isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨h2, hlt⟩, hg⟩ | ⟨hle, hmem⟩
  · exact isP_gcd h2 hlt hg
  · exact smallPrimes_prime p hmem

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 82562) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · exact isPrimeB_sound
  · intro hpr
    have h2 : 2 ≤ p := hpr.two_le
    simp only [isPrimeB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
      decide_eq_true_eq]
    by_cases hle : p ≤ 283
    · exact Or.inr ⟨hle, mem_smallPrimes_of_prime h2 (by omega) hpr⟩
    · left
      refine ⟨⟨h2, by omega⟩, ?_⟩
      have hdvd : Nat.gcd p PP ∣ p := Nat.gcd_dvd_left p PP
      rcases (Nat.dvd_prime hpr).mp hdvd with h1 | hpe
      · exact h1
      · exfalso
        have hdPP : p ∣ PP := hpe ▸ Nat.gcd_dvd_right p PP
        have hmem : p ∈ smallPrimes :=
          prime_mem_of_dvd_prod smallPrimes p hpr smallPrimes_prime (by rwa [← PP_eq])
        have := smallPrimes_le p hmem
        omega

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 82562) :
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
    (hhi : lo + len ≤ 82562) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by
  rw [count_add_eq lo len hhi, hc]

private lemma nth_of_consec (p1 p2 k1 : ℕ) (hc1 : Nat.count Nat.Prime p1 = k1)
    (hp1 : isPrimeB p1 = true) (hp2 : isPrimeB p2 = true)
    (hgap : (List.range' (p1 + 1) (p2 - (p1 + 1))).countP isPrimeB = 0)
    (hlt : p1 < p2) (hhi : p2 ≤ 82562) :
    prime (k1 + 2) = p2 := by
  have hpr1 : p1.Prime := (isPrimeB_iff (by omega)).mp hp1
  have hpr2 : p2.Prime := (isPrimeB_iff hhi).mp hp2
  have hc2 : Nat.count Nat.Prime p2 = k1 + 1 := by
    have h1 : Nat.count Nat.Prime (p1 + 1) = k1 + 1 := by rw [Nat.count_succ, if_pos hpr1, hc1]
    have h2 := count_add_eq (p1 + 1) (p2 - (p1 + 1)) (by omega)
    rw [show p1 + 1 + (p2 - (p1 + 1)) = p2 by omega, h1, hgap, add_zero] at h2
    exact h2
  change Nat.nth Nat.Prime (k1 + 2 - 1) = p2
  rw [show k1 + 2 - 1 = k1 + 1 by omega, ← hc2]
  exact Nat.nth_count hpr2

private lemma sopfr_of_list (n : ℕ) (fs : List ℕ) (hprod : fs.prod = n)
    (hpr : fs.all (fun q => (Nat.ble q 82562 && isPrimeB q)) = true) :
    sopfr n = fs.sum := by
  have hprimes : ∀ q ∈ fs, q.Prime := by
    intro q hq
    have h := List.all_eq_true.mp hpr q hq
    rw [Bool.and_eq_true] at h
    exact (isPrimeB_iff (Nat.le_of_ble_eq_true h.1)).mp h.2
  have hpos : 0 < n := by
    rw [← hprod]
    exact List.prod_pos (fun r hr => (hprimes r hr).pos)
  have hperm : fs.Perm n.primeFactorsList := Nat.primeFactorsList_unique hprod hprimes
  rw [sopfr, ← hperm.sum_eq]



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
private lemma pc_104 : (List.range' 10400 100).countP isPrimeB = 10 := by decide
private lemma pc_105 : (List.range' 10500 100).countP isPrimeB = 8 := by decide
private lemma pc_106 : (List.range' 10600 100).countP isPrimeB = 12 := by decide
private lemma pc_107 : (List.range' 10700 100).countP isPrimeB = 11 := by decide
private lemma pc_108 : (List.range' 10800 100).countP isPrimeB = 10 := by decide
private lemma pc_109 : (List.range' 10900 100).countP isPrimeB = 10 := by decide
private lemma pc_110 : (List.range' 11000 100).countP isPrimeB = 10 := by decide
private lemma pc_111 : (List.range' 11100 100).countP isPrimeB = 11 := by decide
private lemma pc_112 : (List.range' 11200 100).countP isPrimeB = 10 := by decide
private lemma pc_113 : (List.range' 11300 100).countP isPrimeB = 10 := by decide
private lemma pc_114 : (List.range' 11400 100).countP isPrimeB = 11 := by decide
private lemma pc_115 : (List.range' 11500 100).countP isPrimeB = 9 := by decide
private lemma pc_116 : (List.range' 11600 100).countP isPrimeB = 8 := by decide
private lemma pc_117 : (List.range' 11700 100).countP isPrimeB = 9 := by decide
private lemma pc_118 : (List.range' 11800 100).countP isPrimeB = 12 := by decide
private lemma pc_119 : (List.range' 11900 100).countP isPrimeB = 13 := by decide
private lemma pc_120 : (List.range' 12000 100).countP isPrimeB = 9 := by decide
private lemma pc_121 : (List.range' 12100 100).countP isPrimeB = 11 := by decide
private lemma pc_122 : (List.range' 12200 100).countP isPrimeB = 12 := by decide
private lemma pc_123 : (List.range' 12300 100).countP isPrimeB = 9 := by decide
private lemma pc_124 : (List.range' 12400 100).countP isPrimeB = 13 := by decide
private lemma pc_125 : (List.range' 12500 100).countP isPrimeB = 12 := by decide
private lemma pc_126 : (List.range' 12600 100).countP isPrimeB = 12 := by decide
private lemma pc_127 : (List.range' 12700 100).countP isPrimeB = 10 := by decide
private lemma pc_128 : (List.range' 12800 100).countP isPrimeB = 9 := by decide
private lemma pc_129 : (List.range' 12900 100).countP isPrimeB = 12 := by decide
private lemma pc_130 : (List.range' 13000 100).countP isPrimeB = 11 := by decide
private lemma pc_131 : (List.range' 13100 100).countP isPrimeB = 12 := by decide
private lemma pc_132 : (List.range' 13200 100).countP isPrimeB = 9 := by decide
private lemma pc_133 : (List.range' 13300 100).countP isPrimeB = 10 := by decide
private lemma pc_134 : (List.range' 13400 100).countP isPrimeB = 11 := by decide
private lemma pc_135 : (List.range' 13500 100).countP isPrimeB = 8 := by decide
private lemma pc_136 : (List.range' 13600 100).countP isPrimeB = 12 := by decide
private lemma pc_137 : (List.range' 13700 100).countP isPrimeB = 12 := by decide
private lemma pc_138 : (List.range' 13800 100).countP isPrimeB = 9 := by decide
private lemma pc_139 : (List.range' 13900 100).countP isPrimeB = 11 := by decide
private lemma pc_140 : (List.range' 14000 100).countP isPrimeB = 10 := by decide
private lemma pc_141 : (List.range' 14100 100).countP isPrimeB = 8 := by decide
private lemma pc_142 : (List.range' 14200 100).countP isPrimeB = 7 := by decide
private lemma pc_143 : (List.range' 14300 100).countP isPrimeB = 9 := by decide
private lemma pc_144 : (List.range' 14400 100).countP isPrimeB = 12 := by decide
private lemma pc_145 : (List.range' 14500 100).countP isPrimeB = 12 := by decide
private lemma pc_146 : (List.range' 14600 100).countP isPrimeB = 10 := by decide
private lemma pc_147 : (List.range' 14700 100).countP isPrimeB = 14 := by decide
private lemma pc_148 : (List.range' 14800 100).countP isPrimeB = 12 := by decide
private lemma pc_149 : (List.range' 14900 100).countP isPrimeB = 8 := by decide
private lemma pc_150 : (List.range' 15000 100).countP isPrimeB = 9 := by decide
private lemma pc_151 : (List.range' 15100 100).countP isPrimeB = 12 := by decide
private lemma pc_152 : (List.range' 15200 100).countP isPrimeB = 12 := by decide
private lemma pc_153 : (List.range' 15300 100).countP isPrimeB = 12 := by decide
private lemma pc_154 : (List.range' 15400 100).countP isPrimeB = 11 := by decide
private lemma pc_155 : (List.range' 15500 100).countP isPrimeB = 8 := by decide
private lemma pc_156 : (List.range' 15600 100).countP isPrimeB = 13 := by decide
private lemma pc_157 : (List.range' 15700 100).countP isPrimeB = 12 := by decide
private lemma pc_158 : (List.range' 15800 100).countP isPrimeB = 9 := by decide
private lemma pc_159 : (List.range' 15900 100).countP isPrimeB = 10 := by decide
private lemma pc_160 : (List.range' 16000 100).countP isPrimeB = 12 := by decide
private lemma pc_161 : (List.range' 16100 100).countP isPrimeB = 9 := by decide
private lemma pc_162 : (List.range' 16200 100).countP isPrimeB = 8 := by decide
private lemma pc_163 : (List.range' 16300 100).countP isPrimeB = 9 := by decide
private lemma pc_164 : (List.range' 16400 100).countP isPrimeB = 12 := by decide
private lemma pc_165 : (List.range' 16500 100).countP isPrimeB = 7 := by decide
private lemma pc_166 : (List.range' 16600 100).countP isPrimeB = 13 := by decide
private lemma pc_167 : (List.range' 16700 100).countP isPrimeB = 7 := by decide
private lemma pc_168 : (List.range' 16800 100).countP isPrimeB = 9 := by decide
private lemma pc_169 : (List.range' 16900 100).countP isPrimeB = 12 := by decide
private lemma pc_170 : (List.range' 17000 100).countP isPrimeB = 11 := by decide
private lemma pc_171 : (List.range' 17100 100).countP isPrimeB = 9 := by decide
private lemma pc_172 : (List.range' 17200 100).countP isPrimeB = 9 := by decide
private lemma pc_173 : (List.range' 17300 100).countP isPrimeB = 12 := by decide
private lemma pc_174 : (List.range' 17400 100).countP isPrimeB = 13 := by decide
private lemma pc_175 : (List.range' 17500 100).countP isPrimeB = 10 := by decide
private lemma pc_176 : (List.range' 17600 100).countP isPrimeB = 8 := by decide
private lemma pc_177 : (List.range' 17700 100).countP isPrimeB = 10 := by decide
private lemma pc_178 : (List.range' 17800 100).countP isPrimeB = 8 := by decide
private lemma pc_179 : (List.range' 17900 100).countP isPrimeB = 14 := by decide
private lemma pc_180 : (List.range' 18000 100).countP isPrimeB = 10 := by decide
private lemma pc_181 : (List.range' 18100 100).countP isPrimeB = 11 := by decide
private lemma pc_182 : (List.range' 18200 100).countP isPrimeB = 11 := by decide
private lemma pc_183 : (List.range' 18300 100).countP isPrimeB = 11 := by decide
private lemma pc_184 : (List.range' 18400 100).countP isPrimeB = 11 := by decide
private lemma pc_185 : (List.range' 18500 100).countP isPrimeB = 10 := by decide
private lemma pc_186 : (List.range' 18600 100).countP isPrimeB = 6 := by decide
private lemma pc_187 : (List.range' 18700 100).countP isPrimeB = 11 := by decide
private lemma pc_188 : (List.range' 18800 100).countP isPrimeB = 5 := by decide
private lemma pc_189 : (List.range' 18900 100).countP isPrimeB = 8 := by decide
private lemma pc_190 : (List.range' 19000 100).countP isPrimeB = 11 := by decide
private lemma pc_191 : (List.range' 19100 100).countP isPrimeB = 7 := by decide
private lemma pc_192 : (List.range' 19200 100).countP isPrimeB = 11 := by decide
private lemma pc_193 : (List.range' 19300 100).countP isPrimeB = 9 := by decide
private lemma pc_194 : (List.range' 19400 100).countP isPrimeB = 16 := by decide
private lemma pc_195 : (List.range' 19500 100).countP isPrimeB = 11 := by decide
private lemma pc_196 : (List.range' 19600 100).countP isPrimeB = 7 := by decide
private lemma pc_197 : (List.range' 19700 100).countP isPrimeB = 10 := by decide
private lemma pc_198 : (List.range' 19800 100).countP isPrimeB = 10 := by decide
private lemma pc_199 : (List.range' 19900 100).countP isPrimeB = 12 := by decide
private lemma pc_200 : (List.range' 20000 100).countP isPrimeB = 9 := by decide
private lemma pc_201 : (List.range' 20100 100).countP isPrimeB = 13 := by decide
private lemma pc_202 : (List.range' 20200 100).countP isPrimeB = 9 := by decide
private lemma pc_203 : (List.range' 20300 100).countP isPrimeB = 12 := by decide
private lemma pc_204 : (List.range' 20400 100).countP isPrimeB = 8 := by decide
private lemma pc_205 : (List.range' 20500 100).countP isPrimeB = 10 := by decide
private lemma pc_206 : (List.range' 20600 100).countP isPrimeB = 7 := by decide
private lemma pc_207 : (List.range' 20700 100).countP isPrimeB = 12 := by decide
private lemma pc_208 : (List.range' 20800 100).countP isPrimeB = 9 := by decide
private lemma pc_209 : (List.range' 20900 100).countP isPrimeB = 9 := by decide
private lemma pc_210 : (List.range' 21000 100).countP isPrimeB = 11 := by decide
private lemma pc_211 : (List.range' 21100 100).countP isPrimeB = 13 := by decide
private lemma pc_212 : (List.range' 21200 100).countP isPrimeB = 7 := by decide
private lemma pc_213 : (List.range' 21300 100).countP isPrimeB = 11 := by decide
private lemma pc_214 : (List.range' 21400 100).countP isPrimeB = 10 := by decide
private lemma pc_215 : (List.range' 21500 100).countP isPrimeB = 13 := by decide
private lemma pc_216 : (List.range' 21600 100).countP isPrimeB = 9 := by decide
private lemma pc_217 : (List.range' 21700 100).countP isPrimeB = 11 := by decide
private lemma pc_218 : (List.range' 21800 100).countP isPrimeB = 11 := by decide
private lemma pc_219 : (List.range' 21900 100).countP isPrimeB = 8 := by decide
private lemma pc_220 : (List.range' 22000 100).countP isPrimeB = 13 := by decide
private lemma pc_221 : (List.range' 22100 100).countP isPrimeB = 12 := by decide
private lemma pc_222 : (List.range' 22200 100).countP isPrimeB = 9 := by decide
private lemma pc_223 : (List.range' 22300 100).countP isPrimeB = 9 := by decide
private lemma pc_224 : (List.range' 22400 100).countP isPrimeB = 8 := by decide
private lemma pc_225 : (List.range' 22500 100).countP isPrimeB = 9 := by decide
private lemma pc_226 : (List.range' 22600 100).countP isPrimeB = 12 := by decide
private lemma pc_227 : (List.range' 22700 100).countP isPrimeB = 11 := by decide
private lemma pc_228 : (List.range' 22800 100).countP isPrimeB = 8 := by decide
private lemma pc_229 : (List.range' 22900 100).countP isPrimeB = 9 := by decide
private lemma pc_230 : (List.range' 23000 100).countP isPrimeB = 16 := by decide
private lemma pc_231 : (List.range' 23100 100).countP isPrimeB = 8 := by decide
private lemma pc_232 : (List.range' 23200 100).countP isPrimeB = 10 := by decide
private lemma pc_233 : (List.range' 23300 100).countP isPrimeB = 9 := by decide
private lemma pc_234 : (List.range' 23400 100).countP isPrimeB = 6 := by decide
private lemma pc_235 : (List.range' 23500 100).countP isPrimeB = 12 := by decide
private lemma pc_236 : (List.range' 23600 100).countP isPrimeB = 12 := by decide
private lemma pc_237 : (List.range' 23700 100).countP isPrimeB = 9 := by decide
private lemma pc_238 : (List.range' 23800 100).countP isPrimeB = 13 := by decide
private lemma pc_239 : (List.range' 23900 100).countP isPrimeB = 9 := by decide
private lemma pc_240 : (List.range' 24000 100).countP isPrimeB = 13 := by decide
private lemma pc_241 : (List.range' 24100 100).countP isPrimeB = 12 := by decide
private lemma pc_242 : (List.range' 24200 100).countP isPrimeB = 7 := by decide
private lemma pc_243 : (List.range' 24300 100).countP isPrimeB = 8 := by decide
private lemma pc_244 : (List.range' 24400 100).countP isPrimeB = 10 := by decide
private lemma pc_245 : (List.range' 24500 100).countP isPrimeB = 8 := by decide
private lemma pc_246 : (List.range' 24600 100).countP isPrimeB = 9 := by decide
private lemma pc_247 : (List.range' 24700 100).countP isPrimeB = 8 := by decide
private lemma pc_248 : (List.range' 24800 100).countP isPrimeB = 8 := by decide
private lemma pc_249 : (List.range' 24900 100).countP isPrimeB = 11 := by decide
private lemma pc_250 : (List.range' 25000 100).countP isPrimeB = 8 := by decide
private lemma pc_251 : (List.range' 25100 100).countP isPrimeB = 11 := by decide
private lemma pc_252 : (List.range' 25200 100).countP isPrimeB = 7 := by decide
private lemma pc_253 : (List.range' 25300 100).countP isPrimeB = 12 := by decide
private lemma pc_254 : (List.range' 25400 100).countP isPrimeB = 10 := by decide
private lemma pc_255 : (List.range' 25500 100).countP isPrimeB = 8 := by decide
private lemma pc_256 : (List.range' 25600 100).countP isPrimeB = 12 := by decide
private lemma pc_257 : (List.range' 25700 100).countP isPrimeB = 10 := by decide
private lemma pc_258 : (List.range' 25800 100).countP isPrimeB = 8 := by decide
private lemma pc_259 : (List.range' 25900 100).countP isPrimeB = 12 := by decide
private lemma pc_260 : (List.range' 26000 100).countP isPrimeB = 8 := by decide
private lemma pc_261 : (List.range' 26100 100).countP isPrimeB = 11 := by decide
private lemma pc_262 : (List.range' 26200 100).countP isPrimeB = 11 := by decide
private lemma pc_263 : (List.range' 26300 100).countP isPrimeB = 10 := by decide
private lemma pc_264 : (List.range' 26400 100).countP isPrimeB = 10 := by decide
private lemma pc_265 : (List.range' 26500 100).countP isPrimeB = 8 := by decide
private lemma pc_266 : (List.range' 26600 100).countP isPrimeB = 10 := by decide
private lemma pc_267 : (List.range' 26700 100).countP isPrimeB = 11 := by decide
private lemma pc_268 : (List.range' 26800 100).countP isPrimeB = 12 := by decide
private lemma pc_269 : (List.range' 26900 100).countP isPrimeB = 10 := by decide
private lemma pc_270 : (List.range' 27000 100).countP isPrimeB = 10 := by decide
private lemma pc_271 : (List.range' 27100 100).countP isPrimeB = 8 := by decide
private lemma pc_272 : (List.range' 27200 100).countP isPrimeB = 10 := by decide
private lemma pc_273 : (List.range' 27300 100).countP isPrimeB = 5 := by decide
private lemma pc_274 : (List.range' 27400 100).countP isPrimeB = 10 := by decide
private lemma pc_275 : (List.range' 27500 100).countP isPrimeB = 8 := by decide
private lemma pc_276 : (List.range' 27600 100).countP isPrimeB = 9 := by decide
private lemma pc_277 : (List.range' 27700 100).countP isPrimeB = 14 := by decide
private lemma pc_278 : (List.range' 27800 100).countP isPrimeB = 9 := by decide
private lemma pc_279 : (List.range' 27900 100).countP isPrimeB = 11 := by decide
private lemma pc_280 : (List.range' 28000 100).countP isPrimeB = 11 := by decide
private lemma pc_281 : (List.range' 28100 100).countP isPrimeB = 7 := by decide
private lemma pc_282 : (List.range' 28200 100).countP isPrimeB = 9 := by decide
private lemma pc_283 : (List.range' 28300 100).countP isPrimeB = 7 := by decide
private lemma pc_284 : (List.range' 28400 100).countP isPrimeB = 11 := by decide
private lemma pc_285 : (List.range' 28500 100).countP isPrimeB = 12 := by decide
private lemma pc_286 : (List.range' 28600 100).countP isPrimeB = 14 := by decide
private lemma pc_287 : (List.range' 28700 100).countP isPrimeB = 10 := by decide
private lemma pc_288 : (List.range' 28800 100).countP isPrimeB = 9 := by decide
private lemma pc_289 : (List.range' 28900 100).countP isPrimeB = 8 := by decide
private lemma pc_290 : (List.range' 29000 100).countP isPrimeB = 9 := by decide
private lemma pc_291 : (List.range' 29100 100).countP isPrimeB = 11 := by decide
private lemma pc_292 : (List.range' 29200 100).countP isPrimeB = 10 := by decide
private lemma pc_293 : (List.range' 29300 100).countP isPrimeB = 11 := by decide
private lemma pc_294 : (List.range' 29400 100).countP isPrimeB = 9 := by decide
private lemma pc_295 : (List.range' 29500 100).countP isPrimeB = 10 := by decide
private lemma pc_296 : (List.range' 29600 100).countP isPrimeB = 8 := by decide
private lemma pc_297 : (List.range' 29700 100).countP isPrimeB = 7 := by decide
private lemma pc_298 : (List.range' 29800 100).countP isPrimeB = 10 := by decide
private lemma pc_299 : (List.range' 29900 100).countP isPrimeB = 7 := by decide
private lemma pc_300 : (List.range' 30000 100).countP isPrimeB = 9 := by decide
private lemma pc_301 : (List.range' 30100 100).countP isPrimeB = 12 := by decide
private lemma pc_302 : (List.range' 30200 100).countP isPrimeB = 9 := by decide
private lemma pc_303 : (List.range' 30300 100).countP isPrimeB = 9 := by decide
private lemma pc_304 : (List.range' 30400 100).countP isPrimeB = 9 := by decide
private lemma pc_305 : (List.range' 30500 100).countP isPrimeB = 9 := by decide
private lemma pc_306 : (List.range' 30600 100).countP isPrimeB = 9 := by decide
private lemma pc_307 : (List.range' 30700 100).countP isPrimeB = 8 := by decide
private lemma pc_308 : (List.range' 30800 100).countP isPrimeB = 13 := by decide
private lemma pc_309 : (List.range' 30900 100).countP isPrimeB = 8 := by decide
private lemma pc_310 : (List.range' 31000 100).countP isPrimeB = 10 := by decide
private lemma pc_311 : (List.range' 31100 100).countP isPrimeB = 12 := by decide
private lemma pc_312 : (List.range' 31200 100).countP isPrimeB = 11 := by decide
private lemma pc_313 : (List.range' 31300 100).countP isPrimeB = 12 := by decide
private lemma pc_314 : (List.range' 31400 100).countP isPrimeB = 4 := by decide
private lemma pc_315 : (List.range' 31500 100).countP isPrimeB = 10 := by decide
private lemma pc_316 : (List.range' 31600 100).countP isPrimeB = 10 := by decide
private lemma pc_317 : (List.range' 31700 100).countP isPrimeB = 10 := by decide
private lemma pc_318 : (List.range' 31800 100).countP isPrimeB = 7 := by decide
private lemma pc_319 : (List.range' 31900 100).countP isPrimeB = 6 := by decide
private lemma pc_320 : (List.range' 32000 100).countP isPrimeB = 13 := by decide
private lemma pc_321 : (List.range' 32100 100).countP isPrimeB = 9 := by decide
private lemma pc_322 : (List.range' 32200 100).countP isPrimeB = 9 := by decide
private lemma pc_323 : (List.range' 32300 100).countP isPrimeB = 13 := by decide
private lemma pc_324 : (List.range' 32400 100).countP isPrimeB = 11 := by decide
private lemma pc_325 : (List.range' 32500 100).countP isPrimeB = 11 := by decide
private lemma pc_326 : (List.range' 32600 100).countP isPrimeB = 9 := by decide
private lemma pc_327 : (List.range' 32700 100).countP isPrimeB = 10 := by decide
private lemma pc_328 : (List.range' 32800 100).countP isPrimeB = 8 := by decide
private lemma pc_329 : (List.range' 32900 100).countP isPrimeB = 13 := by decide
private lemma pc_330 : (List.range' 33000 100).countP isPrimeB = 10 := by decide
private lemma pc_331 : (List.range' 33100 100).countP isPrimeB = 10 := by decide
private lemma pc_332 : (List.range' 33200 100).countP isPrimeB = 6 := by decide
private lemma pc_333 : (List.range' 33300 100).countP isPrimeB = 12 := by decide
private lemma pc_334 : (List.range' 33400 100).countP isPrimeB = 10 := by decide
private lemma pc_335 : (List.range' 33500 100).countP isPrimeB = 12 := by decide
private lemma pc_336 : (List.range' 33600 100).countP isPrimeB = 10 := by decide
private lemma pc_337 : (List.range' 33700 100).countP isPrimeB = 12 := by decide
private lemma pc_338 : (List.range' 33800 100).countP isPrimeB = 10 := by decide
private lemma pc_339 : (List.range' 33900 100).countP isPrimeB = 8 := by decide
private lemma pc_340 : (List.range' 34000 100).countP isPrimeB = 6 := by decide
private lemma pc_341 : (List.range' 34100 100).countP isPrimeB = 9 := by decide
private lemma pc_342 : (List.range' 34200 100).countP isPrimeB = 11 := by decide
private lemma pc_343 : (List.range' 34300 100).countP isPrimeB = 11 := by decide
private lemma pc_344 : (List.range' 34400 100).countP isPrimeB = 10 := by decide
private lemma pc_345 : (List.range' 34500 100).countP isPrimeB = 10 := by decide
private lemma pc_346 : (List.range' 34600 100).countP isPrimeB = 11 := by decide
private lemma pc_347 : (List.range' 34700 100).countP isPrimeB = 9 := by decide
private lemma pc_348 : (List.range' 34800 100).countP isPrimeB = 10 := by decide
private lemma pc_349 : (List.range' 34900 100).countP isPrimeB = 7 := by decide
private lemma pc_350 : (List.range' 35000 100).countP isPrimeB = 10 := by decide
private lemma pc_351 : (List.range' 35100 100).countP isPrimeB = 9 := by decide
private lemma pc_352 : (List.range' 35200 100).countP isPrimeB = 9 := by decide
private lemma pc_353 : (List.range' 35300 100).countP isPrimeB = 9 := by decide
private lemma pc_354 : (List.range' 35400 100).countP isPrimeB = 9 := by decide
private lemma pc_355 : (List.range' 35500 100).countP isPrimeB = 13 := by decide
private lemma pc_356 : (List.range' 35600 100).countP isPrimeB = 4 := by decide
private lemma pc_357 : (List.range' 35700 100).countP isPrimeB = 7 := by decide
private lemma pc_358 : (List.range' 35800 100).countP isPrimeB = 12 := by decide
private lemma pc_359 : (List.range' 35900 100).countP isPrimeB = 10 := by decide
private lemma pc_360 : (List.range' 36000 100).countP isPrimeB = 10 := by decide
private lemma pc_361 : (List.range' 36100 100).countP isPrimeB = 8 := by decide
private lemma pc_362 : (List.range' 36200 100).countP isPrimeB = 10 := by decide
private lemma pc_363 : (List.range' 36300 100).countP isPrimeB = 9 := by decide
private lemma pc_364 : (List.range' 36400 100).countP isPrimeB = 9 := by decide
private lemma pc_365 : (List.range' 36500 100).countP isPrimeB = 11 := by decide
private lemma pc_366 : (List.range' 36600 100).countP isPrimeB = 10 := by decide
private lemma pc_367 : (List.range' 36700 100).countP isPrimeB = 12 := by decide
private lemma pc_368 : (List.range' 36800 100).countP isPrimeB = 9 := by decide
private lemma pc_369 : (List.range' 36900 100).countP isPrimeB = 11 := by decide
private lemma pc_370 : (List.range' 37000 100).countP isPrimeB = 10 := by decide
private lemma pc_371 : (List.range' 37100 100).countP isPrimeB = 8 := by decide
private lemma pc_372 : (List.range' 37200 100).countP isPrimeB = 7 := by decide
private lemma pc_373 : (List.range' 37300 100).countP isPrimeB = 12 := by decide
private lemma pc_374 : (List.range' 37400 100).countP isPrimeB = 8 := by decide
private lemma pc_375 : (List.range' 37500 100).countP isPrimeB = 15 := by decide
private lemma pc_376 : (List.range' 37600 100).countP isPrimeB = 10 := by decide
private lemma pc_377 : (List.range' 37700 100).countP isPrimeB = 5 := by decide
private lemma pc_378 : (List.range' 37800 100).countP isPrimeB = 10 := by decide
private lemma pc_379 : (List.range' 37900 100).countP isPrimeB = 9 := by decide
private lemma pc_380 : (List.range' 38000 100).countP isPrimeB = 6 := by decide
private lemma pc_381 : (List.range' 38100 100).countP isPrimeB = 9 := by decide
private lemma pc_382 : (List.range' 38200 100).countP isPrimeB = 10 := by decide
private lemma pc_383 : (List.range' 38300 100).countP isPrimeB = 10 := by decide
private lemma pc_384 : (List.range' 38400 100).countP isPrimeB = 6 := by decide
private lemma pc_385 : (List.range' 38500 100).countP isPrimeB = 7 := by decide
private lemma pc_386 : (List.range' 38600 100).countP isPrimeB = 12 := by decide
private lemma pc_387 : (List.range' 38700 100).countP isPrimeB = 11 := by decide
private lemma pc_388 : (List.range' 38800 100).countP isPrimeB = 9 := by decide
private lemma pc_389 : (List.range' 38900 100).countP isPrimeB = 10 := by decide
private lemma pc_390 : (List.range' 39000 100).countP isPrimeB = 8 := by decide
private lemma pc_391 : (List.range' 39100 100).countP isPrimeB = 12 := by decide
private lemma pc_392 : (List.range' 39200 100).countP isPrimeB = 9 := by decide
private lemma pc_393 : (List.range' 39300 100).countP isPrimeB = 12 := by decide
private lemma pc_394 : (List.range' 39400 100).countP isPrimeB = 7 := by decide
private lemma pc_395 : (List.range' 39500 100).countP isPrimeB = 9 := by decide
private lemma pc_396 : (List.range' 39600 100).countP isPrimeB = 8 := by decide
private lemma pc_397 : (List.range' 39700 100).countP isPrimeB = 11 := by decide
private lemma pc_398 : (List.range' 39800 100).countP isPrimeB = 12 := by decide
private lemma pc_399 : (List.range' 39900 100).countP isPrimeB = 8 := by decide
private lemma pc_400 : (List.range' 40000 100).countP isPrimeB = 9 := by decide
private lemma pc_401 : (List.range' 40100 100).countP isPrimeB = 11 := by decide
private lemma pc_402 : (List.range' 40200 100).countP isPrimeB = 8 := by decide
private lemma pc_403 : (List.range' 40300 100).countP isPrimeB = 5 := by decide
private lemma pc_404 : (List.range' 40400 100).countP isPrimeB = 10 := by decide
private lemma pc_405 : (List.range' 40500 100).countP isPrimeB = 10 := by decide
private lemma pc_406 : (List.range' 40600 100).countP isPrimeB = 7 := by decide
private lemma pc_407 : (List.range' 40700 100).countP isPrimeB = 7 := by decide
private lemma pc_408 : (List.range' 40800 100).countP isPrimeB = 13 := by decide
private lemma pc_409 : (List.range' 40900 100).countP isPrimeB = 8 := by decide
private lemma pc_410 : (List.range' 41000 100).countP isPrimeB = 9 := by decide
private lemma pc_411 : (List.range' 41100 100).countP isPrimeB = 11 := by decide
private lemma pc_412 : (List.range' 41200 100).countP isPrimeB = 13 := by decide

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
private lemma count_10500 : Nat.count Nat.Prime 10500 = 1284 := by rw [step_pc 10400 100 10 pc_104 (by omega), count_10400]
private lemma count_10600 : Nat.count Nat.Prime 10600 = 1292 := by rw [step_pc 10500 100 8 pc_105 (by omega), count_10500]
private lemma count_10700 : Nat.count Nat.Prime 10700 = 1304 := by rw [step_pc 10600 100 12 pc_106 (by omega), count_10600]
private lemma count_10800 : Nat.count Nat.Prime 10800 = 1315 := by rw [step_pc 10700 100 11 pc_107 (by omega), count_10700]
private lemma count_10900 : Nat.count Nat.Prime 10900 = 1325 := by rw [step_pc 10800 100 10 pc_108 (by omega), count_10800]
private lemma count_11000 : Nat.count Nat.Prime 11000 = 1335 := by rw [step_pc 10900 100 10 pc_109 (by omega), count_10900]
private lemma count_11100 : Nat.count Nat.Prime 11100 = 1345 := by rw [step_pc 11000 100 10 pc_110 (by omega), count_11000]
private lemma count_11200 : Nat.count Nat.Prime 11200 = 1356 := by rw [step_pc 11100 100 11 pc_111 (by omega), count_11100]
private lemma count_11300 : Nat.count Nat.Prime 11300 = 1366 := by rw [step_pc 11200 100 10 pc_112 (by omega), count_11200]
private lemma count_11400 : Nat.count Nat.Prime 11400 = 1376 := by rw [step_pc 11300 100 10 pc_113 (by omega), count_11300]
private lemma count_11500 : Nat.count Nat.Prime 11500 = 1387 := by rw [step_pc 11400 100 11 pc_114 (by omega), count_11400]
private lemma count_11600 : Nat.count Nat.Prime 11600 = 1396 := by rw [step_pc 11500 100 9 pc_115 (by omega), count_11500]
private lemma count_11700 : Nat.count Nat.Prime 11700 = 1404 := by rw [step_pc 11600 100 8 pc_116 (by omega), count_11600]
private lemma count_11800 : Nat.count Nat.Prime 11800 = 1413 := by rw [step_pc 11700 100 9 pc_117 (by omega), count_11700]
private lemma count_11900 : Nat.count Nat.Prime 11900 = 1425 := by rw [step_pc 11800 100 12 pc_118 (by omega), count_11800]
private lemma count_12000 : Nat.count Nat.Prime 12000 = 1438 := by rw [step_pc 11900 100 13 pc_119 (by omega), count_11900]
private lemma count_12100 : Nat.count Nat.Prime 12100 = 1447 := by rw [step_pc 12000 100 9 pc_120 (by omega), count_12000]
private lemma count_12200 : Nat.count Nat.Prime 12200 = 1458 := by rw [step_pc 12100 100 11 pc_121 (by omega), count_12100]
private lemma count_12300 : Nat.count Nat.Prime 12300 = 1470 := by rw [step_pc 12200 100 12 pc_122 (by omega), count_12200]
private lemma count_12400 : Nat.count Nat.Prime 12400 = 1479 := by rw [step_pc 12300 100 9 pc_123 (by omega), count_12300]
private lemma count_12500 : Nat.count Nat.Prime 12500 = 1492 := by rw [step_pc 12400 100 13 pc_124 (by omega), count_12400]
private lemma count_12600 : Nat.count Nat.Prime 12600 = 1504 := by rw [step_pc 12500 100 12 pc_125 (by omega), count_12500]
private lemma count_12700 : Nat.count Nat.Prime 12700 = 1516 := by rw [step_pc 12600 100 12 pc_126 (by omega), count_12600]
private lemma count_12800 : Nat.count Nat.Prime 12800 = 1526 := by rw [step_pc 12700 100 10 pc_127 (by omega), count_12700]
private lemma count_12900 : Nat.count Nat.Prime 12900 = 1535 := by rw [step_pc 12800 100 9 pc_128 (by omega), count_12800]
private lemma count_13000 : Nat.count Nat.Prime 13000 = 1547 := by rw [step_pc 12900 100 12 pc_129 (by omega), count_12900]
private lemma count_13100 : Nat.count Nat.Prime 13100 = 1558 := by rw [step_pc 13000 100 11 pc_130 (by omega), count_13000]
private lemma count_13200 : Nat.count Nat.Prime 13200 = 1570 := by rw [step_pc 13100 100 12 pc_131 (by omega), count_13100]
private lemma count_13300 : Nat.count Nat.Prime 13300 = 1579 := by rw [step_pc 13200 100 9 pc_132 (by omega), count_13200]
private lemma count_13400 : Nat.count Nat.Prime 13400 = 1589 := by rw [step_pc 13300 100 10 pc_133 (by omega), count_13300]
private lemma count_13500 : Nat.count Nat.Prime 13500 = 1600 := by rw [step_pc 13400 100 11 pc_134 (by omega), count_13400]
private lemma count_13600 : Nat.count Nat.Prime 13600 = 1608 := by rw [step_pc 13500 100 8 pc_135 (by omega), count_13500]
private lemma count_13700 : Nat.count Nat.Prime 13700 = 1620 := by rw [step_pc 13600 100 12 pc_136 (by omega), count_13600]
private lemma count_13800 : Nat.count Nat.Prime 13800 = 1632 := by rw [step_pc 13700 100 12 pc_137 (by omega), count_13700]
private lemma count_13900 : Nat.count Nat.Prime 13900 = 1641 := by rw [step_pc 13800 100 9 pc_138 (by omega), count_13800]
private lemma count_14000 : Nat.count Nat.Prime 14000 = 1652 := by rw [step_pc 13900 100 11 pc_139 (by omega), count_13900]
private lemma count_14100 : Nat.count Nat.Prime 14100 = 1662 := by rw [step_pc 14000 100 10 pc_140 (by omega), count_14000]
private lemma count_14200 : Nat.count Nat.Prime 14200 = 1670 := by rw [step_pc 14100 100 8 pc_141 (by omega), count_14100]
private lemma count_14300 : Nat.count Nat.Prime 14300 = 1677 := by rw [step_pc 14200 100 7 pc_142 (by omega), count_14200]
private lemma count_14400 : Nat.count Nat.Prime 14400 = 1686 := by rw [step_pc 14300 100 9 pc_143 (by omega), count_14300]
private lemma count_14500 : Nat.count Nat.Prime 14500 = 1698 := by rw [step_pc 14400 100 12 pc_144 (by omega), count_14400]
private lemma count_14600 : Nat.count Nat.Prime 14600 = 1710 := by rw [step_pc 14500 100 12 pc_145 (by omega), count_14500]
private lemma count_14700 : Nat.count Nat.Prime 14700 = 1720 := by rw [step_pc 14600 100 10 pc_146 (by omega), count_14600]
private lemma count_14800 : Nat.count Nat.Prime 14800 = 1734 := by rw [step_pc 14700 100 14 pc_147 (by omega), count_14700]
private lemma count_14900 : Nat.count Nat.Prime 14900 = 1746 := by rw [step_pc 14800 100 12 pc_148 (by omega), count_14800]
private lemma count_15000 : Nat.count Nat.Prime 15000 = 1754 := by rw [step_pc 14900 100 8 pc_149 (by omega), count_14900]
private lemma count_15100 : Nat.count Nat.Prime 15100 = 1763 := by rw [step_pc 15000 100 9 pc_150 (by omega), count_15000]
private lemma count_15200 : Nat.count Nat.Prime 15200 = 1775 := by rw [step_pc 15100 100 12 pc_151 (by omega), count_15100]
private lemma count_15300 : Nat.count Nat.Prime 15300 = 1787 := by rw [step_pc 15200 100 12 pc_152 (by omega), count_15200]
private lemma count_15400 : Nat.count Nat.Prime 15400 = 1799 := by rw [step_pc 15300 100 12 pc_153 (by omega), count_15300]
private lemma count_15500 : Nat.count Nat.Prime 15500 = 1810 := by rw [step_pc 15400 100 11 pc_154 (by omega), count_15400]
private lemma count_15600 : Nat.count Nat.Prime 15600 = 1818 := by rw [step_pc 15500 100 8 pc_155 (by omega), count_15500]
private lemma count_15700 : Nat.count Nat.Prime 15700 = 1831 := by rw [step_pc 15600 100 13 pc_156 (by omega), count_15600]
private lemma count_15800 : Nat.count Nat.Prime 15800 = 1843 := by rw [step_pc 15700 100 12 pc_157 (by omega), count_15700]
private lemma count_15900 : Nat.count Nat.Prime 15900 = 1852 := by rw [step_pc 15800 100 9 pc_158 (by omega), count_15800]
private lemma count_16000 : Nat.count Nat.Prime 16000 = 1862 := by rw [step_pc 15900 100 10 pc_159 (by omega), count_15900]
private lemma count_16100 : Nat.count Nat.Prime 16100 = 1874 := by rw [step_pc 16000 100 12 pc_160 (by omega), count_16000]
private lemma count_16200 : Nat.count Nat.Prime 16200 = 1883 := by rw [step_pc 16100 100 9 pc_161 (by omega), count_16100]
private lemma count_16300 : Nat.count Nat.Prime 16300 = 1891 := by rw [step_pc 16200 100 8 pc_162 (by omega), count_16200]
private lemma count_16400 : Nat.count Nat.Prime 16400 = 1900 := by rw [step_pc 16300 100 9 pc_163 (by omega), count_16300]
private lemma count_16500 : Nat.count Nat.Prime 16500 = 1912 := by rw [step_pc 16400 100 12 pc_164 (by omega), count_16400]
private lemma count_16600 : Nat.count Nat.Prime 16600 = 1919 := by rw [step_pc 16500 100 7 pc_165 (by omega), count_16500]
private lemma count_16700 : Nat.count Nat.Prime 16700 = 1932 := by rw [step_pc 16600 100 13 pc_166 (by omega), count_16600]
private lemma count_16800 : Nat.count Nat.Prime 16800 = 1939 := by rw [step_pc 16700 100 7 pc_167 (by omega), count_16700]
private lemma count_16900 : Nat.count Nat.Prime 16900 = 1948 := by rw [step_pc 16800 100 9 pc_168 (by omega), count_16800]
private lemma count_17000 : Nat.count Nat.Prime 17000 = 1960 := by rw [step_pc 16900 100 12 pc_169 (by omega), count_16900]
private lemma count_17100 : Nat.count Nat.Prime 17100 = 1971 := by rw [step_pc 17000 100 11 pc_170 (by omega), count_17000]
private lemma count_17200 : Nat.count Nat.Prime 17200 = 1980 := by rw [step_pc 17100 100 9 pc_171 (by omega), count_17100]
private lemma count_17300 : Nat.count Nat.Prime 17300 = 1989 := by rw [step_pc 17200 100 9 pc_172 (by omega), count_17200]
private lemma count_17400 : Nat.count Nat.Prime 17400 = 2001 := by rw [step_pc 17300 100 12 pc_173 (by omega), count_17300]
private lemma count_17500 : Nat.count Nat.Prime 17500 = 2014 := by rw [step_pc 17400 100 13 pc_174 (by omega), count_17400]
private lemma count_17600 : Nat.count Nat.Prime 17600 = 2024 := by rw [step_pc 17500 100 10 pc_175 (by omega), count_17500]
private lemma count_17700 : Nat.count Nat.Prime 17700 = 2032 := by rw [step_pc 17600 100 8 pc_176 (by omega), count_17600]
private lemma count_17800 : Nat.count Nat.Prime 17800 = 2042 := by rw [step_pc 17700 100 10 pc_177 (by omega), count_17700]
private lemma count_17900 : Nat.count Nat.Prime 17900 = 2050 := by rw [step_pc 17800 100 8 pc_178 (by omega), count_17800]
private lemma count_18000 : Nat.count Nat.Prime 18000 = 2064 := by rw [step_pc 17900 100 14 pc_179 (by omega), count_17900]
private lemma count_18100 : Nat.count Nat.Prime 18100 = 2074 := by rw [step_pc 18000 100 10 pc_180 (by omega), count_18000]
private lemma count_18200 : Nat.count Nat.Prime 18200 = 2085 := by rw [step_pc 18100 100 11 pc_181 (by omega), count_18100]
private lemma count_18300 : Nat.count Nat.Prime 18300 = 2096 := by rw [step_pc 18200 100 11 pc_182 (by omega), count_18200]
private lemma count_18400 : Nat.count Nat.Prime 18400 = 2107 := by rw [step_pc 18300 100 11 pc_183 (by omega), count_18300]
private lemma count_18500 : Nat.count Nat.Prime 18500 = 2118 := by rw [step_pc 18400 100 11 pc_184 (by omega), count_18400]
private lemma count_18600 : Nat.count Nat.Prime 18600 = 2128 := by rw [step_pc 18500 100 10 pc_185 (by omega), count_18500]
private lemma count_18700 : Nat.count Nat.Prime 18700 = 2134 := by rw [step_pc 18600 100 6 pc_186 (by omega), count_18600]
private lemma count_18800 : Nat.count Nat.Prime 18800 = 2145 := by rw [step_pc 18700 100 11 pc_187 (by omega), count_18700]
private lemma count_18900 : Nat.count Nat.Prime 18900 = 2150 := by rw [step_pc 18800 100 5 pc_188 (by omega), count_18800]
private lemma count_19000 : Nat.count Nat.Prime 19000 = 2158 := by rw [step_pc 18900 100 8 pc_189 (by omega), count_18900]
private lemma count_19100 : Nat.count Nat.Prime 19100 = 2169 := by rw [step_pc 19000 100 11 pc_190 (by omega), count_19000]
private lemma count_19200 : Nat.count Nat.Prime 19200 = 2176 := by rw [step_pc 19100 100 7 pc_191 (by omega), count_19100]
private lemma count_19300 : Nat.count Nat.Prime 19300 = 2187 := by rw [step_pc 19200 100 11 pc_192 (by omega), count_19200]
private lemma count_19400 : Nat.count Nat.Prime 19400 = 2196 := by rw [step_pc 19300 100 9 pc_193 (by omega), count_19300]
private lemma count_19500 : Nat.count Nat.Prime 19500 = 2212 := by rw [step_pc 19400 100 16 pc_194 (by omega), count_19400]
private lemma count_19600 : Nat.count Nat.Prime 19600 = 2223 := by rw [step_pc 19500 100 11 pc_195 (by omega), count_19500]
private lemma count_19700 : Nat.count Nat.Prime 19700 = 2230 := by rw [step_pc 19600 100 7 pc_196 (by omega), count_19600]
private lemma count_19800 : Nat.count Nat.Prime 19800 = 2240 := by rw [step_pc 19700 100 10 pc_197 (by omega), count_19700]
private lemma count_19900 : Nat.count Nat.Prime 19900 = 2250 := by rw [step_pc 19800 100 10 pc_198 (by omega), count_19800]
private lemma count_20000 : Nat.count Nat.Prime 20000 = 2262 := by rw [step_pc 19900 100 12 pc_199 (by omega), count_19900]
private lemma count_20100 : Nat.count Nat.Prime 20100 = 2271 := by rw [step_pc 20000 100 9 pc_200 (by omega), count_20000]
private lemma count_20200 : Nat.count Nat.Prime 20200 = 2284 := by rw [step_pc 20100 100 13 pc_201 (by omega), count_20100]
private lemma count_20300 : Nat.count Nat.Prime 20300 = 2293 := by rw [step_pc 20200 100 9 pc_202 (by omega), count_20200]
private lemma count_20400 : Nat.count Nat.Prime 20400 = 2305 := by rw [step_pc 20300 100 12 pc_203 (by omega), count_20300]
private lemma count_20500 : Nat.count Nat.Prime 20500 = 2313 := by rw [step_pc 20400 100 8 pc_204 (by omega), count_20400]
private lemma count_20600 : Nat.count Nat.Prime 20600 = 2323 := by rw [step_pc 20500 100 10 pc_205 (by omega), count_20500]
private lemma count_20700 : Nat.count Nat.Prime 20700 = 2330 := by rw [step_pc 20600 100 7 pc_206 (by omega), count_20600]
private lemma count_20800 : Nat.count Nat.Prime 20800 = 2342 := by rw [step_pc 20700 100 12 pc_207 (by omega), count_20700]
private lemma count_20900 : Nat.count Nat.Prime 20900 = 2351 := by rw [step_pc 20800 100 9 pc_208 (by omega), count_20800]
private lemma count_21000 : Nat.count Nat.Prime 21000 = 2360 := by rw [step_pc 20900 100 9 pc_209 (by omega), count_20900]
private lemma count_21100 : Nat.count Nat.Prime 21100 = 2371 := by rw [step_pc 21000 100 11 pc_210 (by omega), count_21000]
private lemma count_21200 : Nat.count Nat.Prime 21200 = 2384 := by rw [step_pc 21100 100 13 pc_211 (by omega), count_21100]
private lemma count_21300 : Nat.count Nat.Prime 21300 = 2391 := by rw [step_pc 21200 100 7 pc_212 (by omega), count_21200]
private lemma count_21400 : Nat.count Nat.Prime 21400 = 2402 := by rw [step_pc 21300 100 11 pc_213 (by omega), count_21300]
private lemma count_21500 : Nat.count Nat.Prime 21500 = 2412 := by rw [step_pc 21400 100 10 pc_214 (by omega), count_21400]
private lemma count_21600 : Nat.count Nat.Prime 21600 = 2425 := by rw [step_pc 21500 100 13 pc_215 (by omega), count_21500]
private lemma count_21700 : Nat.count Nat.Prime 21700 = 2434 := by rw [step_pc 21600 100 9 pc_216 (by omega), count_21600]
private lemma count_21800 : Nat.count Nat.Prime 21800 = 2445 := by rw [step_pc 21700 100 11 pc_217 (by omega), count_21700]
private lemma count_21900 : Nat.count Nat.Prime 21900 = 2456 := by rw [step_pc 21800 100 11 pc_218 (by omega), count_21800]
private lemma count_22000 : Nat.count Nat.Prime 22000 = 2464 := by rw [step_pc 21900 100 8 pc_219 (by omega), count_21900]
private lemma count_22100 : Nat.count Nat.Prime 22100 = 2477 := by rw [step_pc 22000 100 13 pc_220 (by omega), count_22000]
private lemma count_22200 : Nat.count Nat.Prime 22200 = 2489 := by rw [step_pc 22100 100 12 pc_221 (by omega), count_22100]
private lemma count_22300 : Nat.count Nat.Prime 22300 = 2498 := by rw [step_pc 22200 100 9 pc_222 (by omega), count_22200]
private lemma count_22400 : Nat.count Nat.Prime 22400 = 2507 := by rw [step_pc 22300 100 9 pc_223 (by omega), count_22300]
private lemma count_22500 : Nat.count Nat.Prime 22500 = 2515 := by rw [step_pc 22400 100 8 pc_224 (by omega), count_22400]
private lemma count_22600 : Nat.count Nat.Prime 22600 = 2524 := by rw [step_pc 22500 100 9 pc_225 (by omega), count_22500]
private lemma count_22700 : Nat.count Nat.Prime 22700 = 2536 := by rw [step_pc 22600 100 12 pc_226 (by omega), count_22600]
private lemma count_22800 : Nat.count Nat.Prime 22800 = 2547 := by rw [step_pc 22700 100 11 pc_227 (by omega), count_22700]
private lemma count_22900 : Nat.count Nat.Prime 22900 = 2555 := by rw [step_pc 22800 100 8 pc_228 (by omega), count_22800]
private lemma count_23000 : Nat.count Nat.Prime 23000 = 2564 := by rw [step_pc 22900 100 9 pc_229 (by omega), count_22900]
private lemma count_23100 : Nat.count Nat.Prime 23100 = 2580 := by rw [step_pc 23000 100 16 pc_230 (by omega), count_23000]
private lemma count_23200 : Nat.count Nat.Prime 23200 = 2588 := by rw [step_pc 23100 100 8 pc_231 (by omega), count_23100]
private lemma count_23300 : Nat.count Nat.Prime 23300 = 2598 := by rw [step_pc 23200 100 10 pc_232 (by omega), count_23200]
private lemma count_23400 : Nat.count Nat.Prime 23400 = 2607 := by rw [step_pc 23300 100 9 pc_233 (by omega), count_23300]
private lemma count_23500 : Nat.count Nat.Prime 23500 = 2613 := by rw [step_pc 23400 100 6 pc_234 (by omega), count_23400]
private lemma count_23600 : Nat.count Nat.Prime 23600 = 2625 := by rw [step_pc 23500 100 12 pc_235 (by omega), count_23500]
private lemma count_23700 : Nat.count Nat.Prime 23700 = 2637 := by rw [step_pc 23600 100 12 pc_236 (by omega), count_23600]
private lemma count_23800 : Nat.count Nat.Prime 23800 = 2646 := by rw [step_pc 23700 100 9 pc_237 (by omega), count_23700]
private lemma count_23900 : Nat.count Nat.Prime 23900 = 2659 := by rw [step_pc 23800 100 13 pc_238 (by omega), count_23800]
private lemma count_24000 : Nat.count Nat.Prime 24000 = 2668 := by rw [step_pc 23900 100 9 pc_239 (by omega), count_23900]
private lemma count_24100 : Nat.count Nat.Prime 24100 = 2681 := by rw [step_pc 24000 100 13 pc_240 (by omega), count_24000]
private lemma count_24200 : Nat.count Nat.Prime 24200 = 2693 := by rw [step_pc 24100 100 12 pc_241 (by omega), count_24100]
private lemma count_24300 : Nat.count Nat.Prime 24300 = 2700 := by rw [step_pc 24200 100 7 pc_242 (by omega), count_24200]
private lemma count_24400 : Nat.count Nat.Prime 24400 = 2708 := by rw [step_pc 24300 100 8 pc_243 (by omega), count_24300]
private lemma count_24500 : Nat.count Nat.Prime 24500 = 2718 := by rw [step_pc 24400 100 10 pc_244 (by omega), count_24400]
private lemma count_24600 : Nat.count Nat.Prime 24600 = 2726 := by rw [step_pc 24500 100 8 pc_245 (by omega), count_24500]
private lemma count_24700 : Nat.count Nat.Prime 24700 = 2735 := by rw [step_pc 24600 100 9 pc_246 (by omega), count_24600]
private lemma count_24800 : Nat.count Nat.Prime 24800 = 2743 := by rw [step_pc 24700 100 8 pc_247 (by omega), count_24700]
private lemma count_24900 : Nat.count Nat.Prime 24900 = 2751 := by rw [step_pc 24800 100 8 pc_248 (by omega), count_24800]
private lemma count_25000 : Nat.count Nat.Prime 25000 = 2762 := by rw [step_pc 24900 100 11 pc_249 (by omega), count_24900]
private lemma count_25100 : Nat.count Nat.Prime 25100 = 2770 := by rw [step_pc 25000 100 8 pc_250 (by omega), count_25000]
private lemma count_25200 : Nat.count Nat.Prime 25200 = 2781 := by rw [step_pc 25100 100 11 pc_251 (by omega), count_25100]
private lemma count_25300 : Nat.count Nat.Prime 25300 = 2788 := by rw [step_pc 25200 100 7 pc_252 (by omega), count_25200]
private lemma count_25400 : Nat.count Nat.Prime 25400 = 2800 := by rw [step_pc 25300 100 12 pc_253 (by omega), count_25300]
private lemma count_25500 : Nat.count Nat.Prime 25500 = 2810 := by rw [step_pc 25400 100 10 pc_254 (by omega), count_25400]
private lemma count_25600 : Nat.count Nat.Prime 25600 = 2818 := by rw [step_pc 25500 100 8 pc_255 (by omega), count_25500]
private lemma count_25700 : Nat.count Nat.Prime 25700 = 2830 := by rw [step_pc 25600 100 12 pc_256 (by omega), count_25600]
private lemma count_25800 : Nat.count Nat.Prime 25800 = 2840 := by rw [step_pc 25700 100 10 pc_257 (by omega), count_25700]
private lemma count_25900 : Nat.count Nat.Prime 25900 = 2848 := by rw [step_pc 25800 100 8 pc_258 (by omega), count_25800]
private lemma count_26000 : Nat.count Nat.Prime 26000 = 2860 := by rw [step_pc 25900 100 12 pc_259 (by omega), count_25900]
private lemma count_26100 : Nat.count Nat.Prime 26100 = 2868 := by rw [step_pc 26000 100 8 pc_260 (by omega), count_26000]
private lemma count_26200 : Nat.count Nat.Prime 26200 = 2879 := by rw [step_pc 26100 100 11 pc_261 (by omega), count_26100]
private lemma count_26300 : Nat.count Nat.Prime 26300 = 2890 := by rw [step_pc 26200 100 11 pc_262 (by omega), count_26200]
private lemma count_26400 : Nat.count Nat.Prime 26400 = 2900 := by rw [step_pc 26300 100 10 pc_263 (by omega), count_26300]
private lemma count_26500 : Nat.count Nat.Prime 26500 = 2910 := by rw [step_pc 26400 100 10 pc_264 (by omega), count_26400]
private lemma count_26600 : Nat.count Nat.Prime 26600 = 2918 := by rw [step_pc 26500 100 8 pc_265 (by omega), count_26500]
private lemma count_26700 : Nat.count Nat.Prime 26700 = 2928 := by rw [step_pc 26600 100 10 pc_266 (by omega), count_26600]
private lemma count_26800 : Nat.count Nat.Prime 26800 = 2939 := by rw [step_pc 26700 100 11 pc_267 (by omega), count_26700]
private lemma count_26900 : Nat.count Nat.Prime 26900 = 2951 := by rw [step_pc 26800 100 12 pc_268 (by omega), count_26800]
private lemma count_27000 : Nat.count Nat.Prime 27000 = 2961 := by rw [step_pc 26900 100 10 pc_269 (by omega), count_26900]
private lemma count_27100 : Nat.count Nat.Prime 27100 = 2971 := by rw [step_pc 27000 100 10 pc_270 (by omega), count_27000]
private lemma count_27200 : Nat.count Nat.Prime 27200 = 2979 := by rw [step_pc 27100 100 8 pc_271 (by omega), count_27100]
private lemma count_27300 : Nat.count Nat.Prime 27300 = 2989 := by rw [step_pc 27200 100 10 pc_272 (by omega), count_27200]
private lemma count_27400 : Nat.count Nat.Prime 27400 = 2994 := by rw [step_pc 27300 100 5 pc_273 (by omega), count_27300]
private lemma count_27500 : Nat.count Nat.Prime 27500 = 3004 := by rw [step_pc 27400 100 10 pc_274 (by omega), count_27400]
private lemma count_27600 : Nat.count Nat.Prime 27600 = 3012 := by rw [step_pc 27500 100 8 pc_275 (by omega), count_27500]
private lemma count_27700 : Nat.count Nat.Prime 27700 = 3021 := by rw [step_pc 27600 100 9 pc_276 (by omega), count_27600]
private lemma count_27800 : Nat.count Nat.Prime 27800 = 3035 := by rw [step_pc 27700 100 14 pc_277 (by omega), count_27700]
private lemma count_27900 : Nat.count Nat.Prime 27900 = 3044 := by rw [step_pc 27800 100 9 pc_278 (by omega), count_27800]
private lemma count_28000 : Nat.count Nat.Prime 28000 = 3055 := by rw [step_pc 27900 100 11 pc_279 (by omega), count_27900]
private lemma count_28100 : Nat.count Nat.Prime 28100 = 3066 := by rw [step_pc 28000 100 11 pc_280 (by omega), count_28000]
private lemma count_28200 : Nat.count Nat.Prime 28200 = 3073 := by rw [step_pc 28100 100 7 pc_281 (by omega), count_28100]
private lemma count_28300 : Nat.count Nat.Prime 28300 = 3082 := by rw [step_pc 28200 100 9 pc_282 (by omega), count_28200]
private lemma count_28400 : Nat.count Nat.Prime 28400 = 3089 := by rw [step_pc 28300 100 7 pc_283 (by omega), count_28300]
private lemma count_28500 : Nat.count Nat.Prime 28500 = 3100 := by rw [step_pc 28400 100 11 pc_284 (by omega), count_28400]
private lemma count_28600 : Nat.count Nat.Prime 28600 = 3112 := by rw [step_pc 28500 100 12 pc_285 (by omega), count_28500]
private lemma count_28700 : Nat.count Nat.Prime 28700 = 3126 := by rw [step_pc 28600 100 14 pc_286 (by omega), count_28600]
private lemma count_28800 : Nat.count Nat.Prime 28800 = 3136 := by rw [step_pc 28700 100 10 pc_287 (by omega), count_28700]
private lemma count_28900 : Nat.count Nat.Prime 28900 = 3145 := by rw [step_pc 28800 100 9 pc_288 (by omega), count_28800]
private lemma count_29000 : Nat.count Nat.Prime 29000 = 3153 := by rw [step_pc 28900 100 8 pc_289 (by omega), count_28900]
private lemma count_29100 : Nat.count Nat.Prime 29100 = 3162 := by rw [step_pc 29000 100 9 pc_290 (by omega), count_29000]
private lemma count_29200 : Nat.count Nat.Prime 29200 = 3173 := by rw [step_pc 29100 100 11 pc_291 (by omega), count_29100]
private lemma count_29300 : Nat.count Nat.Prime 29300 = 3183 := by rw [step_pc 29200 100 10 pc_292 (by omega), count_29200]
private lemma count_29400 : Nat.count Nat.Prime 29400 = 3194 := by rw [step_pc 29300 100 11 pc_293 (by omega), count_29300]
private lemma count_29500 : Nat.count Nat.Prime 29500 = 3203 := by rw [step_pc 29400 100 9 pc_294 (by omega), count_29400]
private lemma count_29600 : Nat.count Nat.Prime 29600 = 3213 := by rw [step_pc 29500 100 10 pc_295 (by omega), count_29500]
private lemma count_29700 : Nat.count Nat.Prime 29700 = 3221 := by rw [step_pc 29600 100 8 pc_296 (by omega), count_29600]
private lemma count_29800 : Nat.count Nat.Prime 29800 = 3228 := by rw [step_pc 29700 100 7 pc_297 (by omega), count_29700]
private lemma count_29900 : Nat.count Nat.Prime 29900 = 3238 := by rw [step_pc 29800 100 10 pc_298 (by omega), count_29800]
private lemma count_30000 : Nat.count Nat.Prime 30000 = 3245 := by rw [step_pc 29900 100 7 pc_299 (by omega), count_29900]
private lemma count_30100 : Nat.count Nat.Prime 30100 = 3254 := by rw [step_pc 30000 100 9 pc_300 (by omega), count_30000]
private lemma count_30200 : Nat.count Nat.Prime 30200 = 3266 := by rw [step_pc 30100 100 12 pc_301 (by omega), count_30100]
private lemma count_30300 : Nat.count Nat.Prime 30300 = 3275 := by rw [step_pc 30200 100 9 pc_302 (by omega), count_30200]
private lemma count_30400 : Nat.count Nat.Prime 30400 = 3284 := by rw [step_pc 30300 100 9 pc_303 (by omega), count_30300]
private lemma count_30500 : Nat.count Nat.Prime 30500 = 3293 := by rw [step_pc 30400 100 9 pc_304 (by omega), count_30400]
private lemma count_30600 : Nat.count Nat.Prime 30600 = 3302 := by rw [step_pc 30500 100 9 pc_305 (by omega), count_30500]
private lemma count_30700 : Nat.count Nat.Prime 30700 = 3311 := by rw [step_pc 30600 100 9 pc_306 (by omega), count_30600]
private lemma count_30800 : Nat.count Nat.Prime 30800 = 3319 := by rw [step_pc 30700 100 8 pc_307 (by omega), count_30700]
private lemma count_30900 : Nat.count Nat.Prime 30900 = 3332 := by rw [step_pc 30800 100 13 pc_308 (by omega), count_30800]
private lemma count_31000 : Nat.count Nat.Prime 31000 = 3340 := by rw [step_pc 30900 100 8 pc_309 (by omega), count_30900]
private lemma count_31100 : Nat.count Nat.Prime 31100 = 3350 := by rw [step_pc 31000 100 10 pc_310 (by omega), count_31000]
private lemma count_31200 : Nat.count Nat.Prime 31200 = 3362 := by rw [step_pc 31100 100 12 pc_311 (by omega), count_31100]
private lemma count_31300 : Nat.count Nat.Prime 31300 = 3373 := by rw [step_pc 31200 100 11 pc_312 (by omega), count_31200]
private lemma count_31400 : Nat.count Nat.Prime 31400 = 3385 := by rw [step_pc 31300 100 12 pc_313 (by omega), count_31300]
private lemma count_31500 : Nat.count Nat.Prime 31500 = 3389 := by rw [step_pc 31400 100 4 pc_314 (by omega), count_31400]
private lemma count_31600 : Nat.count Nat.Prime 31600 = 3399 := by rw [step_pc 31500 100 10 pc_315 (by omega), count_31500]
private lemma count_31700 : Nat.count Nat.Prime 31700 = 3409 := by rw [step_pc 31600 100 10 pc_316 (by omega), count_31600]
private lemma count_31800 : Nat.count Nat.Prime 31800 = 3419 := by rw [step_pc 31700 100 10 pc_317 (by omega), count_31700]
private lemma count_31900 : Nat.count Nat.Prime 31900 = 3426 := by rw [step_pc 31800 100 7 pc_318 (by omega), count_31800]
private lemma count_32000 : Nat.count Nat.Prime 32000 = 3432 := by rw [step_pc 31900 100 6 pc_319 (by omega), count_31900]
private lemma count_32100 : Nat.count Nat.Prime 32100 = 3445 := by rw [step_pc 32000 100 13 pc_320 (by omega), count_32000]
private lemma count_32200 : Nat.count Nat.Prime 32200 = 3454 := by rw [step_pc 32100 100 9 pc_321 (by omega), count_32100]
private lemma count_32300 : Nat.count Nat.Prime 32300 = 3463 := by rw [step_pc 32200 100 9 pc_322 (by omega), count_32200]
private lemma count_32400 : Nat.count Nat.Prime 32400 = 3476 := by rw [step_pc 32300 100 13 pc_323 (by omega), count_32300]
private lemma count_32500 : Nat.count Nat.Prime 32500 = 3487 := by rw [step_pc 32400 100 11 pc_324 (by omega), count_32400]
private lemma count_32600 : Nat.count Nat.Prime 32600 = 3498 := by rw [step_pc 32500 100 11 pc_325 (by omega), count_32500]
private lemma count_32700 : Nat.count Nat.Prime 32700 = 3507 := by rw [step_pc 32600 100 9 pc_326 (by omega), count_32600]
private lemma count_32800 : Nat.count Nat.Prime 32800 = 3517 := by rw [step_pc 32700 100 10 pc_327 (by omega), count_32700]
private lemma count_32900 : Nat.count Nat.Prime 32900 = 3525 := by rw [step_pc 32800 100 8 pc_328 (by omega), count_32800]
private lemma count_33000 : Nat.count Nat.Prime 33000 = 3538 := by rw [step_pc 32900 100 13 pc_329 (by omega), count_32900]
private lemma count_33100 : Nat.count Nat.Prime 33100 = 3548 := by rw [step_pc 33000 100 10 pc_330 (by omega), count_33000]
private lemma count_33200 : Nat.count Nat.Prime 33200 = 3558 := by rw [step_pc 33100 100 10 pc_331 (by omega), count_33100]
private lemma count_33300 : Nat.count Nat.Prime 33300 = 3564 := by rw [step_pc 33200 100 6 pc_332 (by omega), count_33200]
private lemma count_33400 : Nat.count Nat.Prime 33400 = 3576 := by rw [step_pc 33300 100 12 pc_333 (by omega), count_33300]
private lemma count_33500 : Nat.count Nat.Prime 33500 = 3586 := by rw [step_pc 33400 100 10 pc_334 (by omega), count_33400]
private lemma count_33600 : Nat.count Nat.Prime 33600 = 3598 := by rw [step_pc 33500 100 12 pc_335 (by omega), count_33500]
private lemma count_33700 : Nat.count Nat.Prime 33700 = 3608 := by rw [step_pc 33600 100 10 pc_336 (by omega), count_33600]
private lemma count_33800 : Nat.count Nat.Prime 33800 = 3620 := by rw [step_pc 33700 100 12 pc_337 (by omega), count_33700]
private lemma count_33900 : Nat.count Nat.Prime 33900 = 3630 := by rw [step_pc 33800 100 10 pc_338 (by omega), count_33800]
private lemma count_34000 : Nat.count Nat.Prime 34000 = 3638 := by rw [step_pc 33900 100 8 pc_339 (by omega), count_33900]
private lemma count_34100 : Nat.count Nat.Prime 34100 = 3644 := by rw [step_pc 34000 100 6 pc_340 (by omega), count_34000]
private lemma count_34200 : Nat.count Nat.Prime 34200 = 3653 := by rw [step_pc 34100 100 9 pc_341 (by omega), count_34100]
private lemma count_34300 : Nat.count Nat.Prime 34300 = 3664 := by rw [step_pc 34200 100 11 pc_342 (by omega), count_34200]
private lemma count_34400 : Nat.count Nat.Prime 34400 = 3675 := by rw [step_pc 34300 100 11 pc_343 (by omega), count_34300]
private lemma count_34500 : Nat.count Nat.Prime 34500 = 3685 := by rw [step_pc 34400 100 10 pc_344 (by omega), count_34400]
private lemma count_34600 : Nat.count Nat.Prime 34600 = 3695 := by rw [step_pc 34500 100 10 pc_345 (by omega), count_34500]
private lemma count_34700 : Nat.count Nat.Prime 34700 = 3706 := by rw [step_pc 34600 100 11 pc_346 (by omega), count_34600]
private lemma count_34800 : Nat.count Nat.Prime 34800 = 3715 := by rw [step_pc 34700 100 9 pc_347 (by omega), count_34700]
private lemma count_34900 : Nat.count Nat.Prime 34900 = 3725 := by rw [step_pc 34800 100 10 pc_348 (by omega), count_34800]
private lemma count_35000 : Nat.count Nat.Prime 35000 = 3732 := by rw [step_pc 34900 100 7 pc_349 (by omega), count_34900]
private lemma count_35100 : Nat.count Nat.Prime 35100 = 3742 := by rw [step_pc 35000 100 10 pc_350 (by omega), count_35000]
private lemma count_35200 : Nat.count Nat.Prime 35200 = 3751 := by rw [step_pc 35100 100 9 pc_351 (by omega), count_35100]
private lemma count_35300 : Nat.count Nat.Prime 35300 = 3760 := by rw [step_pc 35200 100 9 pc_352 (by omega), count_35200]
private lemma count_35400 : Nat.count Nat.Prime 35400 = 3769 := by rw [step_pc 35300 100 9 pc_353 (by omega), count_35300]
private lemma count_35500 : Nat.count Nat.Prime 35500 = 3778 := by rw [step_pc 35400 100 9 pc_354 (by omega), count_35400]
private lemma count_35600 : Nat.count Nat.Prime 35600 = 3791 := by rw [step_pc 35500 100 13 pc_355 (by omega), count_35500]
private lemma count_35700 : Nat.count Nat.Prime 35700 = 3795 := by rw [step_pc 35600 100 4 pc_356 (by omega), count_35600]
private lemma count_35800 : Nat.count Nat.Prime 35800 = 3802 := by rw [step_pc 35700 100 7 pc_357 (by omega), count_35700]
private lemma count_35900 : Nat.count Nat.Prime 35900 = 3814 := by rw [step_pc 35800 100 12 pc_358 (by omega), count_35800]
private lemma count_36000 : Nat.count Nat.Prime 36000 = 3824 := by rw [step_pc 35900 100 10 pc_359 (by omega), count_35900]
private lemma count_36100 : Nat.count Nat.Prime 36100 = 3834 := by rw [step_pc 36000 100 10 pc_360 (by omega), count_36000]
private lemma count_36200 : Nat.count Nat.Prime 36200 = 3842 := by rw [step_pc 36100 100 8 pc_361 (by omega), count_36100]
private lemma count_36300 : Nat.count Nat.Prime 36300 = 3852 := by rw [step_pc 36200 100 10 pc_362 (by omega), count_36200]
private lemma count_36400 : Nat.count Nat.Prime 36400 = 3861 := by rw [step_pc 36300 100 9 pc_363 (by omega), count_36300]
private lemma count_36500 : Nat.count Nat.Prime 36500 = 3870 := by rw [step_pc 36400 100 9 pc_364 (by omega), count_36400]
private lemma count_36600 : Nat.count Nat.Prime 36600 = 3881 := by rw [step_pc 36500 100 11 pc_365 (by omega), count_36500]
private lemma count_36700 : Nat.count Nat.Prime 36700 = 3891 := by rw [step_pc 36600 100 10 pc_366 (by omega), count_36600]
private lemma count_36800 : Nat.count Nat.Prime 36800 = 3903 := by rw [step_pc 36700 100 12 pc_367 (by omega), count_36700]
private lemma count_36900 : Nat.count Nat.Prime 36900 = 3912 := by rw [step_pc 36800 100 9 pc_368 (by omega), count_36800]
private lemma count_37000 : Nat.count Nat.Prime 37000 = 3923 := by rw [step_pc 36900 100 11 pc_369 (by omega), count_36900]
private lemma count_37100 : Nat.count Nat.Prime 37100 = 3933 := by rw [step_pc 37000 100 10 pc_370 (by omega), count_37000]
private lemma count_37200 : Nat.count Nat.Prime 37200 = 3941 := by rw [step_pc 37100 100 8 pc_371 (by omega), count_37100]
private lemma count_37300 : Nat.count Nat.Prime 37300 = 3948 := by rw [step_pc 37200 100 7 pc_372 (by omega), count_37200]
private lemma count_37400 : Nat.count Nat.Prime 37400 = 3960 := by rw [step_pc 37300 100 12 pc_373 (by omega), count_37300]
private lemma count_37500 : Nat.count Nat.Prime 37500 = 3968 := by rw [step_pc 37400 100 8 pc_374 (by omega), count_37400]
private lemma count_37600 : Nat.count Nat.Prime 37600 = 3983 := by rw [step_pc 37500 100 15 pc_375 (by omega), count_37500]
private lemma count_37700 : Nat.count Nat.Prime 37700 = 3993 := by rw [step_pc 37600 100 10 pc_376 (by omega), count_37600]
private lemma count_37800 : Nat.count Nat.Prime 37800 = 3998 := by rw [step_pc 37700 100 5 pc_377 (by omega), count_37700]
private lemma count_37900 : Nat.count Nat.Prime 37900 = 4008 := by rw [step_pc 37800 100 10 pc_378 (by omega), count_37800]
private lemma count_38000 : Nat.count Nat.Prime 38000 = 4017 := by rw [step_pc 37900 100 9 pc_379 (by omega), count_37900]
private lemma count_38100 : Nat.count Nat.Prime 38100 = 4023 := by rw [step_pc 38000 100 6 pc_380 (by omega), count_38000]
private lemma count_38200 : Nat.count Nat.Prime 38200 = 4032 := by rw [step_pc 38100 100 9 pc_381 (by omega), count_38100]
private lemma count_38300 : Nat.count Nat.Prime 38300 = 4042 := by rw [step_pc 38200 100 10 pc_382 (by omega), count_38200]
private lemma count_38400 : Nat.count Nat.Prime 38400 = 4052 := by rw [step_pc 38300 100 10 pc_383 (by omega), count_38300]
private lemma count_38500 : Nat.count Nat.Prime 38500 = 4058 := by rw [step_pc 38400 100 6 pc_384 (by omega), count_38400]
private lemma count_38600 : Nat.count Nat.Prime 38600 = 4065 := by rw [step_pc 38500 100 7 pc_385 (by omega), count_38500]
private lemma count_38700 : Nat.count Nat.Prime 38700 = 4077 := by rw [step_pc 38600 100 12 pc_386 (by omega), count_38600]
private lemma count_38800 : Nat.count Nat.Prime 38800 = 4088 := by rw [step_pc 38700 100 11 pc_387 (by omega), count_38700]
private lemma count_38900 : Nat.count Nat.Prime 38900 = 4097 := by rw [step_pc 38800 100 9 pc_388 (by omega), count_38800]
private lemma count_39000 : Nat.count Nat.Prime 39000 = 4107 := by rw [step_pc 38900 100 10 pc_389 (by omega), count_38900]
private lemma count_39100 : Nat.count Nat.Prime 39100 = 4115 := by rw [step_pc 39000 100 8 pc_390 (by omega), count_39000]
private lemma count_39200 : Nat.count Nat.Prime 39200 = 4127 := by rw [step_pc 39100 100 12 pc_391 (by omega), count_39100]
private lemma count_39300 : Nat.count Nat.Prime 39300 = 4136 := by rw [step_pc 39200 100 9 pc_392 (by omega), count_39200]
private lemma count_39400 : Nat.count Nat.Prime 39400 = 4148 := by rw [step_pc 39300 100 12 pc_393 (by omega), count_39300]
private lemma count_39500 : Nat.count Nat.Prime 39500 = 4155 := by rw [step_pc 39400 100 7 pc_394 (by omega), count_39400]
private lemma count_39600 : Nat.count Nat.Prime 39600 = 4164 := by rw [step_pc 39500 100 9 pc_395 (by omega), count_39500]
private lemma count_39700 : Nat.count Nat.Prime 39700 = 4172 := by rw [step_pc 39600 100 8 pc_396 (by omega), count_39600]
private lemma count_39800 : Nat.count Nat.Prime 39800 = 4183 := by rw [step_pc 39700 100 11 pc_397 (by omega), count_39700]
private lemma count_39900 : Nat.count Nat.Prime 39900 = 4195 := by rw [step_pc 39800 100 12 pc_398 (by omega), count_39800]
private lemma count_40000 : Nat.count Nat.Prime 40000 = 4203 := by rw [step_pc 39900 100 8 pc_399 (by omega), count_39900]
private lemma count_40100 : Nat.count Nat.Prime 40100 = 4212 := by rw [step_pc 40000 100 9 pc_400 (by omega), count_40000]
private lemma count_40200 : Nat.count Nat.Prime 40200 = 4223 := by rw [step_pc 40100 100 11 pc_401 (by omega), count_40100]
private lemma count_40300 : Nat.count Nat.Prime 40300 = 4231 := by rw [step_pc 40200 100 8 pc_402 (by omega), count_40200]
private lemma count_40400 : Nat.count Nat.Prime 40400 = 4236 := by rw [step_pc 40300 100 5 pc_403 (by omega), count_40300]
private lemma count_40500 : Nat.count Nat.Prime 40500 = 4246 := by rw [step_pc 40400 100 10 pc_404 (by omega), count_40400]
private lemma count_40600 : Nat.count Nat.Prime 40600 = 4256 := by rw [step_pc 40500 100 10 pc_405 (by omega), count_40500]
private lemma count_40700 : Nat.count Nat.Prime 40700 = 4263 := by rw [step_pc 40600 100 7 pc_406 (by omega), count_40600]
private lemma count_40800 : Nat.count Nat.Prime 40800 = 4270 := by rw [step_pc 40700 100 7 pc_407 (by omega), count_40700]
private lemma count_40900 : Nat.count Nat.Prime 40900 = 4283 := by rw [step_pc 40800 100 13 pc_408 (by omega), count_40800]
private lemma count_41000 : Nat.count Nat.Prime 41000 = 4291 := by rw [step_pc 40900 100 8 pc_409 (by omega), count_40900]
private lemma count_41100 : Nat.count Nat.Prime 41100 = 4300 := by rw [step_pc 41000 100 9 pc_410 (by omega), count_41000]
private lemma count_41200 : Nat.count Nat.Prime 41200 = 4311 := by rw [step_pc 41100 100 11 pc_411 (by omega), count_41100]
private lemma count_41300 : Nat.count Nat.Prime 41300 = 4324 := by rw [step_pc 41200 100 13 pc_412 (by omega), count_41200]

private lemma wit_91 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 91 := by
  have hc1 : Nat.count Nat.Prime 1531 = 241 := by
    have := count_add_eq 1500 (1531 - 1500) (by omega)
    rw [show 1500 + (1531 - 1500) = 1531 by omega, count_1500] at this
    rw [this]; exact by decide
  have h1 : prime 242 = 1531 := by
    change Nat.nth Nat.Prime (242 - 1) = 1531
    rw [show 242 - 1 = 241 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (242 + 1) = 1543 :=
    nth_of_consec 1531 1543 241 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨242, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 3074 [2, 29, 53] (by decide) (by decide)]
  norm_num
private lemma wit_92 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 92 := by
  have hc1 : Nat.count Nat.Prime 8431 = 1054 := by
    have := count_add_eq 8400 (8431 - 8400) (by omega)
    rw [show 8400 + (8431 - 8400) = 8431 by omega, count_8400] at this
    rw [this]; exact by decide
  have h1 : prime 1055 = 8431 := by
    change Nat.nth Nat.Prime (1055 - 1) = 8431
    rw [show 1055 - 1 = 1054 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1055 + 1) = 8443 :=
    nth_of_consec 8431 8443 1054 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1055, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 16874 [2, 11, 13, 59] (by decide) (by decide)]
  norm_num
private lemma wit_93 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 93 := by
  have hc1 : Nat.count Nat.Prime 797 = 138 := by
    have := count_add_eq 700 (797 - 700) (by omega)
    rw [show 700 + (797 - 700) = 797 by omega, count_700] at this
    rw [this]; exact by decide
  have h1 : prime 139 = 797 := by
    change Nat.nth Nat.Prime (139 - 1) = 797
    rw [show 139 - 1 = 138 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (139 + 1) = 809 :=
    nth_of_consec 797 809 138 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨139, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 1606 [2, 11, 73] (by decide) (by decide)]
  norm_num
private lemma wit_94 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 94 := by
  have hc1 : Nat.count Nat.Prime 5107 = 682 := by
    have := count_add_eq 5100 (5107 - 5100) (by omega)
    rw [show 5100 + (5107 - 5100) = 5107 by omega, count_5100] at this
    rw [this]; exact by decide
  have h1 : prime 683 = 5107 := by
    change Nat.nth Nat.Prime (683 - 1) = 5107
    rw [show 683 - 1 = 682 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (683 + 1) = 5113 :=
    nth_of_consec 5107 5113 682 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨683, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 10220 [2, 2, 5, 7, 73] (by decide) (by decide)]
  norm_num
private lemma wit_95 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 95 := by
  have hc1 : Nat.count Nat.Prime 1103 = 184 := by
    have := count_add_eq 1100 (1103 - 1100) (by omega)
    rw [show 1100 + (1103 - 1100) = 1103 by omega, count_1100] at this
    rw [this]; exact by decide
  have h1 : prime 185 = 1103 := by
    change Nat.nth Nat.Prime (185 - 1) = 1103
    rw [show 185 - 1 = 184 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (185 + 1) = 1109 :=
    nth_of_consec 1103 1109 184 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨185, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 2212 [2, 2, 7, 79] (by decide) (by decide)]
  norm_num
private lemma wit_96 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 96 := by
  have hc1 : Nat.count Nat.Prime 5903 = 776 := by
    have := count_add_eq 5900 (5903 - 5900) (by omega)
    rw [show 5900 + (5903 - 5900) = 5903 by omega, count_5900] at this
    rw [this]; exact by decide
  have h1 : prime 777 = 5903 := by
    change Nat.nth Nat.Prime (777 - 1) = 5903
    rw [show 777 - 1 = 776 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (777 + 1) = 5923 :=
    nth_of_consec 5903 5923 776 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨777, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 20 [2, 2, 5] (by decide) (by decide),
      sopfr_of_list 11826 [2, 3, 3, 3, 3, 73] (by decide) (by decide)]
  norm_num
private lemma wit_97 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 97 := by
  have hc1 : Nat.count Nat.Prime 743 = 131 := by
    have := count_add_eq 700 (743 - 700) (by omega)
    rw [show 700 + (743 - 700) = 743 by omega, count_700] at this
    rw [this]; exact by decide
  have h1 : prime 132 = 743 := by
    change Nat.nth Nat.Prime (132 - 1) = 743
    rw [show 132 - 1 = 131 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (132 + 1) = 751 :=
    nth_of_consec 743 751 131 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨132, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 1494 [2, 3, 3, 83] (by decide) (by decide)]
  norm_num
private lemma wit_98 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 98 := by
  have hc1 : Nat.count Nat.Prime 2239 = 332 := by
    have := count_add_eq 2200 (2239 - 2200) (by omega)
    rw [show 2200 + (2239 - 2200) = 2239 by omega, count_2200] at this
    rw [this]; exact by decide
  have h1 : prime 333 = 2239 := by
    change Nat.nth Nat.Prime (333 - 1) = 2239
    rw [show 333 - 1 = 332 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (333 + 1) = 2243 :=
    nth_of_consec 2239 2243 332 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨333, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 4482 [2, 3, 3, 3, 83] (by decide) (by decide)]
  norm_num
private lemma wit_99 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 99 := by
  have hc1 : Nat.count Nat.Prime 1657 = 259 := by
    have := count_add_eq 1600 (1657 - 1600) (by omega)
    rw [show 1600 + (1657 - 1600) = 1657 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 260 = 1657 := by
    change Nat.nth Nat.Prime (260 - 1) = 1657
    rw [show 260 - 1 = 259 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (260 + 1) = 1663 :=
    nth_of_consec 1657 1663 259 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨260, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 3320 [2, 2, 2, 5, 83] (by decide) (by decide)]
  norm_num
private lemma wit_100 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 100 := by
  have hc1 : Nat.count Nat.Prime 353 = 70 := by
    have := count_add_eq 300 (353 - 300) (by omega)
    rw [show 300 + (353 - 300) = 353 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 71 = 353 := by
    change Nat.nth Nat.Prime (71 - 1) = 353
    rw [show 71 - 1 = 70 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (71 + 1) = 359 :=
    nth_of_consec 353 359 70 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨71, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 712 [2, 2, 2, 89] (by decide) (by decide)]
  norm_num
private lemma wit_101 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 101 := by
  have hc1 : Nat.count Nat.Prime 3079 = 439 := by
    have := count_add_eq 3000 (3079 - 3000) (by omega)
    rw [show 3000 + (3079 - 3000) = 3079 by omega, count_3000] at this
    rw [this]; exact by decide
  have h1 : prime 440 = 3079 := by
    change Nat.nth Nat.Prime (440 - 1) = 3079
    rw [show 440 - 1 = 439 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (440 + 1) = 3083 :=
    nth_of_consec 3079 3083 439 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨440, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 6162 [2, 3, 13, 79] (by decide) (by decide)]
  norm_num
private lemma wit_102 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 102 := by
  have hc1 : Nat.count Nat.Prime 2069 = 311 := by
    have := count_add_eq 2000 (2069 - 2000) (by omega)
    rw [show 2000 + (2069 - 2000) = 2069 by omega, count_2000] at this
    rw [this]; exact by decide
  have h1 : prime 312 = 2069 := by
    change Nat.nth Nat.Prime (312 - 1) = 2069
    rw [show 312 - 1 = 311 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (312 + 1) = 2081 :=
    nth_of_consec 2069 2081 311 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨312, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 4150 [2, 5, 5, 83] (by decide) (by decide)]
  norm_num
private lemma wit_103 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 103 := by
  have hc1 : Nat.count Nat.Prime 5477 = 722 := by
    have := count_add_eq 5400 (5477 - 5400) (by omega)
    rw [show 5400 + (5477 - 5400) = 5477 by omega, count_5400] at this
    rw [this]; exact by decide
  have h1 : prime 723 = 5477 := by
    change Nat.nth Nat.Prime (723 - 1) = 5477
    rw [show 723 - 1 = 722 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (723 + 1) = 5479 :=
    nth_of_consec 5477 5479 722 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨723, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 10956 [2, 2, 3, 11, 83] (by decide) (by decide)]
  norm_num
private lemma wit_104 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 104 := by
  have hc1 : Nat.count Nat.Prime 4271 = 585 := by
    have := count_add_eq 4200 (4271 - 4200) (by omega)
    rw [show 4200 + (4271 - 4200) = 4271 by omega, count_4200] at this
    rw [this]; exact by decide
  have h1 : prime 586 = 4271 := by
    change Nat.nth Nat.Prime (586 - 1) = 4271
    rw [show 586 - 1 = 585 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (586 + 1) = 4273 :=
    nth_of_consec 4271 4273 585 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨586, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 8544 [2, 2, 2, 2, 2, 3, 89] (by decide) (by decide)]
  norm_num
private lemma wit_105 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 105 := by
  have hc1 : Nat.count Nat.Prime 1777 = 274 := by
    have := count_add_eq 1700 (1777 - 1700) (by omega)
    rw [show 1700 + (1777 - 1700) = 1777 by omega, count_1700] at this
    rw [this]; exact by decide
  have h1 : prime 275 = 1777 := by
    change Nat.nth Nat.Prime (275 - 1) = 1777
    rw [show 275 - 1 = 274 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (275 + 1) = 1783 :=
    nth_of_consec 1777 1783 274 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨275, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 3560 [2, 2, 2, 5, 89] (by decide) (by decide)]
  norm_num
private lemma wit_106 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 106 := by
  have hc1 : Nat.count Nat.Prime 4003 = 551 := by
    have := count_add_eq 4000 (4003 - 4000) (by omega)
    rw [show 4000 + (4003 - 4000) = 4003 by omega, count_4000] at this
    rw [this]; exact by decide
  have h1 : prime 552 = 4003 := by
    change Nat.nth Nat.Prime (552 - 1) = 4003
    rw [show 552 - 1 = 551 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (552 + 1) = 4007 :=
    nth_of_consec 4003 4007 551 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨552, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 8010 [2, 3, 3, 5, 89] (by decide) (by decide)]
  norm_num
private lemma wit_107 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 107 := by
  have hc1 : Nat.count Nat.Prime 6833 = 879 := by
    have := count_add_eq 6800 (6833 - 6800) (by omega)
    rw [show 6800 + (6833 - 6800) = 6833 by omega, count_6800] at this
    rw [this]; exact by decide
  have h1 : prime 880 = 6833 := by
    change Nat.nth Nat.Prime (880 - 1) = 6833
    rw [show 880 - 1 = 879 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (880 + 1) = 6841 :=
    nth_of_consec 6833 6841 879 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨880, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 13674 [2, 3, 43, 53] (by decide) (by decide)]
  norm_num
private lemma wit_108 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 108 := by
  have hc1 : Nat.count Nat.Prime 9127 = 1130 := by
    have := count_add_eq 9100 (9127 - 9100) (by omega)
    rw [show 9100 + (9127 - 9100) = 9127 by omega, count_9100] at this
    rw [this]; exact by decide
  have h1 : prime 1131 = 9127 := by
    change Nat.nth Nat.Prime (1131 - 1) = 9127
    rw [show 1131 - 1 = 1130 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1131 + 1) = 9133 :=
    nth_of_consec 9127 9133 1130 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1131, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 18260 [2, 2, 5, 11, 83] (by decide) (by decide)]
  norm_num
private lemma wit_109 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 109 := by
  have hc1 : Nat.count Nat.Prime 27091 = 2970 := by
    have := count_add_eq 27000 (27091 - 27000) (by omega)
    rw [show 27000 + (27091 - 27000) = 27091 by omega, count_27000] at this
    rw [this]; exact by decide
  have h1 : prime 2971 = 27091 := by
    change Nat.nth Nat.Prime (2971 - 1) = 27091
    rw [show 2971 - 1 = 2970 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (2971 + 1) = 27103 :=
    nth_of_consec 27091 27103 2970 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨2971, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 54194 [2, 7, 7, 7, 79] (by decide) (by decide)]
  norm_num
private lemma wit_110 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 110 := by
  have hc1 : Nat.count Nat.Prime 2477 = 366 := by
    have := count_add_eq 2400 (2477 - 2400) (by omega)
    rw [show 2400 + (2477 - 2400) = 2477 by omega, count_2400] at this
    rw [this]; exact by decide
  have h1 : prime 367 = 2477 := by
    change Nat.nth Nat.Prime (367 - 1) = 2477
    rw [show 367 - 1 = 366 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (367 + 1) = 2503 :=
    nth_of_consec 2477 2503 366 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨367, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 26 [2, 13] (by decide) (by decide),
      sopfr_of_list 4980 [2, 2, 3, 5, 83] (by decide) (by decide)]
  norm_num
private lemma wit_111 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 111 := by
  have hc1 : Nat.count Nat.Prime 577 = 105 := by
    have := count_add_eq 500 (577 - 500) (by omega)
    rw [show 500 + (577 - 500) = 577 by omega, count_500] at this
    rw [this]; exact by decide
  have h1 : prime 106 = 577 := by
    change Nat.nth Nat.Prime (106 - 1) = 577
    rw [show 106 - 1 = 105 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (106 + 1) = 587 :=
    nth_of_consec 577 587 105 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨106, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 1164 [2, 2, 3, 97] (by decide) (by decide)]
  norm_num
private lemma wit_112 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 112 := by
  have hc1 : Nat.count Nat.Prime 307 = 62 := by
    have := count_add_eq 300 (307 - 300) (by omega)
    rw [show 300 + (307 - 300) = 307 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 63 = 307 := by
    change Nat.nth Nat.Prime (63 - 1) = 307
    rw [show 63 - 1 = 62 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (63 + 1) = 311 :=
    nth_of_consec 307 311 62 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨63, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 618 [2, 3, 103] (by decide) (by decide)]
  norm_num
private lemma wit_113 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 113 := by
  have hc1 : Nat.count Nat.Prime 907 = 154 := by
    have := count_add_eq 900 (907 - 900) (by omega)
    rw [show 900 + (907 - 900) = 907 by omega, count_900] at this
    rw [this]; exact by decide
  have h1 : prime 155 = 907 := by
    change Nat.nth Nat.Prime (155 - 1) = 907
    rw [show 155 - 1 = 154 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (155 + 1) = 911 :=
    nth_of_consec 907 911 154 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨155, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 1818 [2, 3, 3, 101] (by decide) (by decide)]
  norm_num
private lemma wit_114 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 114 := by
  have hc1 : Nat.count Nat.Prime 5591 = 737 := by
    have := count_add_eq 5500 (5591 - 5500) (by omega)
    rw [show 5500 + (5591 - 5500) = 5591 by omega, count_5500] at this
    rw [this]; exact by decide
  have h1 : prime 738 = 5591 := by
    change Nat.nth Nat.Prime (738 - 1) = 5591
    rw [show 738 - 1 = 737 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (738 + 1) = 5623 :=
    nth_of_consec 5591 5623 737 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨738, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 32 [2, 2, 2, 2, 2] (by decide) (by decide),
      sopfr_of_list 11214 [2, 3, 3, 7, 89] (by decide) (by decide)]
  norm_num
private lemma wit_115 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 115 := by
  have hc1 : Nat.count Nat.Prime 2713 = 395 := by
    have := count_add_eq 2700 (2713 - 2700) (by omega)
    rw [show 2700 + (2713 - 2700) = 2713 by omega, count_2700] at this
    rw [this]; exact by decide
  have h1 : prime 396 = 2713 := by
    change Nat.nth Nat.Prime (396 - 1) = 2713
    rw [show 396 - 1 = 395 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (396 + 1) = 2719 :=
    nth_of_consec 2713 2719 395 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨396, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 5432 [2, 2, 2, 7, 97] (by decide) (by decide)]
  norm_num
private lemma wit_116 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 116 := by
  have hc1 : Nat.count Nat.Prime 641 = 115 := by
    have := count_add_eq 600 (641 - 600) (by omega)
    rw [show 600 + (641 - 600) = 641 by omega, count_600] at this
    rw [this]; exact by decide
  have h1 : prime 116 = 641 := by
    change Nat.nth Nat.Prime (116 - 1) = 641
    rw [show 116 - 1 = 115 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (116 + 1) = 643 :=
    nth_of_consec 641 643 115 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨116, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 1284 [2, 2, 3, 107] (by decide) (by decide)]
  norm_num
private lemma wit_117 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 117 := by
  have hc1 : Nat.count Nat.Prime 509 = 96 := by
    have := count_add_eq 500 (509 - 500) (by omega)
    rw [show 500 + (509 - 500) = 509 by omega, count_500] at this
    rw [this]; exact by decide
  have h1 : prime 97 = 509 := by
    change Nat.nth Nat.Prime (97 - 1) = 509
    rw [show 97 - 1 = 96 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (97 + 1) = 521 :=
    nth_of_consec 509 521 96 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨97, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 1030 [2, 5, 103] (by decide) (by decide)]
  norm_num
private lemma wit_118 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 118 := by
  have hc1 : Nat.count Nat.Prime 7253 = 927 := by
    have := count_add_eq 7200 (7253 - 7200) (by omega)
    rw [show 7200 + (7253 - 7200) = 7253 by omega, count_7200] at this
    rw [this]; exact by decide
  have h1 : prime 928 = 7253 := by
    change Nat.nth Nat.Prime (928 - 1) = 7253
    rw [show 928 - 1 = 927 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (928 + 1) = 7283 :=
    nth_of_consec 7253 7283 927 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨928, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 30 [2, 3, 5] (by decide) (by decide),
      sopfr_of_list 14536 [2, 2, 2, 23, 79] (by decide) (by decide)]
  norm_num
private lemma wit_119 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 119 := by
  have hc1 : Nat.count Nat.Prime 10861 = 1320 := by
    have := count_add_eq 10800 (10861 - 10800) (by omega)
    rw [show 10800 + (10861 - 10800) = 10861 by omega, count_10800] at this
    rw [this]; exact by decide
  have h1 : prime 1321 = 10861 := by
    change Nat.nth Nat.Prime (1321 - 1) = 10861
    rw [show 1321 - 1 = 1320 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1321 + 1) = 10867 :=
    nth_of_consec 10861 10867 1320 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1321, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 21728 [2, 2, 2, 2, 2, 7, 97] (by decide) (by decide)]
  norm_num
private lemma wit_120 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 120 := by
  have hc1 : Nat.count Nat.Prime 433 = 83 := by
    have := count_add_eq 400 (433 - 400) (by omega)
    rw [show 400 + (433 - 400) = 433 by omega, count_400] at this
    rw [this]; exact by decide
  have h1 : prime 84 = 433 := by
    change Nat.nth Nat.Prime (84 - 1) = 433
    rw [show 84 - 1 = 83 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (84 + 1) = 439 :=
    nth_of_consec 433 439 83 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨84, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 872 [2, 2, 2, 109] (by decide) (by decide)]
  norm_num
private lemma wit_121 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 121 := by
  have hc1 : Nat.count Nat.Prime 2113 = 318 := by
    have := count_add_eq 2100 (2113 - 2100) (by omega)
    rw [show 2100 + (2113 - 2100) = 2113 by omega, count_2100] at this
    rw [this]; exact by decide
  have h1 : prime 319 = 2113 := by
    change Nat.nth Nat.Prime (319 - 1) = 2113
    rw [show 319 - 1 = 318 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (319 + 1) = 2129 :=
    nth_of_consec 2113 2129 318 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨319, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 16 [2, 2, 2, 2] (by decide) (by decide),
      sopfr_of_list 4242 [2, 3, 7, 101] (by decide) (by decide)]
  norm_num
private lemma wit_122 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 122 := by
  have hc1 : Nat.count Nat.Prime 1847 = 282 := by
    have := count_add_eq 1800 (1847 - 1800) (by omega)
    rw [show 1800 + (1847 - 1800) = 1847 by omega, count_1800] at this
    rw [this]; exact by decide
  have h1 : prime 283 = 1847 := by
    change Nat.nth Nat.Prime (283 - 1) = 1847
    rw [show 283 - 1 = 282 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (283 + 1) = 1861 :=
    nth_of_consec 1847 1861 282 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨283, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide),
      sopfr_of_list 3708 [2, 2, 3, 3, 103] (by decide) (by decide)]
  norm_num
private lemma wit_123 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 123 := by
  have hc1 : Nat.count Nat.Prime 1307 = 213 := by
    have := count_add_eq 1300 (1307 - 1300) (by omega)
    rw [show 1300 + (1307 - 1300) = 1307 by omega, count_1300] at this
    rw [this]; exact by decide
  have h1 : prime 214 = 1307 := by
    change Nat.nth Nat.Prime (214 - 1) = 1307
    rw [show 214 - 1 = 213 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (214 + 1) = 1319 :=
    nth_of_consec 1307 1319 213 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨214, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 2626 [2, 13, 101] (by decide) (by decide)]
  norm_num
private lemma wit_124 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 124 := by
  have hc1 : Nat.count Nat.Prime 1741 = 270 := by
    have := count_add_eq 1700 (1741 - 1700) (by omega)
    rw [show 1700 + (1741 - 1700) = 1741 by omega, count_1700] at this
    rw [this]; exact by decide
  have h1 : prime 271 = 1741 := by
    change Nat.nth Nat.Prime (271 - 1) = 1741
    rw [show 271 - 1 = 270 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (271 + 1) = 1747 :=
    nth_of_consec 1741 1747 270 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨271, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 3488 [2, 2, 2, 2, 2, 109] (by decide) (by decide)]
  norm_num
private lemma wit_125 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 125 := by
  have hc1 : Nat.count Nat.Prime 2243 = 333 := by
    have := count_add_eq 2200 (2243 - 2200) (by omega)
    rw [show 2200 + (2243 - 2200) = 2243 by omega, count_2200] at this
    rw [this]; exact by decide
  have h1 : prime 334 = 2243 := by
    change Nat.nth Nat.Prime (334 - 1) = 2243
    rw [show 334 - 1 = 333 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (334 + 1) = 2251 :=
    nth_of_consec 2243 2251 333 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨334, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 4494 [2, 3, 7, 107] (by decide) (by decide)]
  norm_num
private lemma wit_126 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 126 := by
  have hc1 : Nat.count Nat.Prime 2711 = 394 := by
    have := count_add_eq 2700 (2711 - 2700) (by omega)
    rw [show 2700 + (2711 - 2700) = 2711 by omega, count_2700] at this
    rw [this]; exact by decide
  have h1 : prime 395 = 2711 := by
    change Nat.nth Nat.Prime (395 - 1) = 2711
    rw [show 395 - 1 = 394 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (395 + 1) = 2713 :=
    nth_of_consec 2711 2713 394 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨395, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 5424 [2, 2, 2, 2, 3, 113] (by decide) (by decide)]
  norm_num
private lemma wit_127 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 127 := by
  have hc1 : Nat.count Nat.Prime 1693 = 263 := by
    have := count_add_eq 1600 (1693 - 1600) (by omega)
    rw [show 1600 + (1693 - 1600) = 1693 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 264 = 1693 := by
    change Nat.nth Nat.Prime (264 - 1) = 1693
    rw [show 264 - 1 = 263 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (264 + 1) = 1697 :=
    nth_of_consec 1693 1697 263 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨264, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 3390 [2, 3, 5, 113] (by decide) (by decide)]
  norm_num
private lemma wit_128 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 128 := by
  have hc1 : Nat.count Nat.Prime 6793 = 874 := by
    have := count_add_eq 6700 (6793 - 6700) (by omega)
    rw [show 6700 + (6793 - 6700) = 6793 by omega, count_6700] at this
    rw [this]; exact by decide
  have h1 : prime 875 = 6793 := by
    change Nat.nth Nat.Prime (875 - 1) = 6793
    rw [show 875 - 1 = 874 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (875 + 1) = 6803 :=
    nth_of_consec 6793 6803 874 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨875, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 13596 [2, 2, 3, 11, 103] (by decide) (by decide)]
  norm_num
private lemma wit_129 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 129 := by
  have hc1 : Nat.count Nat.Prime 6779 = 871 := by
    have := count_add_eq 6700 (6779 - 6700) (by omega)
    rw [show 6700 + (6779 - 6700) = 6779 by omega, count_6700] at this
    rw [this]; exact by decide
  have h1 : prime 872 = 6779 := by
    change Nat.nth Nat.Prime (872 - 1) = 6779
    rw [show 872 - 1 = 871 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (872 + 1) = 6781 :=
    nth_of_consec 6779 6781 871 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨872, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 13560 [2, 2, 2, 3, 5, 113] (by decide) (by decide)]
  norm_num
private lemma wit_130 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 130 := by
  have hc1 : Nat.count Nat.Prime 2029 = 307 := by
    have := count_add_eq 2000 (2029 - 2000) (by omega)
    rw [show 2000 + (2029 - 2000) = 2029 by omega, count_2000] at this
    rw [this]; exact by decide
  have h1 : prime 308 = 2029 := by
    change Nat.nth Nat.Prime (308 - 1) = 2029
    rw [show 308 - 1 = 307 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (308 + 1) = 2039 :=
    nth_of_consec 2029 2039 307 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨308, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 4068 [2, 2, 3, 3, 113] (by decide) (by decide)]
  norm_num
private lemma wit_131 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 131 := by
  have hc1 : Nat.count Nat.Prime 2557 = 374 := by
    have := count_add_eq 2500 (2557 - 2500) (by omega)
    rw [show 2500 + (2557 - 2500) = 2557 by omega, count_2500] at this
    rw [this]; exact by decide
  have h1 : prime 375 = 2557 := by
    change Nat.nth Nat.Prime (375 - 1) = 2557
    rw [show 375 - 1 = 374 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (375 + 1) = 2579 :=
    nth_of_consec 2557 2579 374 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨375, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 22 [2, 11] (by decide) (by decide),
      sopfr_of_list 5136 [2, 2, 2, 2, 3, 107] (by decide) (by decide)]
  norm_num
private lemma wit_132 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 132 := by
  have hc1 : Nat.count Nat.Prime 1951 = 296 := by
    have := count_add_eq 1900 (1951 - 1900) (by omega)
    rw [show 1900 + (1951 - 1900) = 1951 by omega, count_1900] at this
    rw [this]; exact by decide
  have h1 : prime 297 = 1951 := by
    change Nat.nth Nat.Prime (297 - 1) = 1951
    rw [show 297 - 1 = 296 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (297 + 1) = 1973 :=
    nth_of_consec 1951 1973 296 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨297, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 22 [2, 11] (by decide) (by decide),
      sopfr_of_list 3924 [2, 2, 3, 3, 109] (by decide) (by decide)]
  norm_num
private lemma wit_133 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 133 := by
  have hc1 : Nat.count Nat.Prime 1237 = 202 := by
    have := count_add_eq 1200 (1237 - 1200) (by omega)
    rw [show 1200 + (1237 - 1200) = 1237 by omega, count_1200] at this
    rw [this]; exact by decide
  have h1 : prime 203 = 1237 := by
    change Nat.nth Nat.Prime (203 - 1) = 1237
    rw [show 203 - 1 = 202 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (203 + 1) = 1249 :=
    nth_of_consec 1237 1249 202 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨203, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 2486 [2, 11, 113] (by decide) (by decide)]
  norm_num
private lemma wit_134 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 134 := by
  have hc1 : Nat.count Nat.Prime 7433 = 941 := by
    have := count_add_eq 7400 (7433 - 7400) (by omega)
    rw [show 7400 + (7433 - 7400) = 7433 by omega, count_7400] at this
    rw [this]; exact by decide
  have h1 : prime 942 = 7433 := by
    change Nat.nth Nat.Prime (942 - 1) = 7433
    rw [show 942 - 1 = 941 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (942 + 1) = 7451 :=
    nth_of_consec 7433 7451 941 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨942, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 18 [2, 3, 3] (by decide) (by decide),
      sopfr_of_list 14884 [2, 2, 61, 61] (by decide) (by decide)]
  norm_num
private lemma wit_135 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 135 := by
  have hc1 : Nat.count Nat.Prime 11117 = 1346 := by
    have := count_add_eq 11100 (11117 - 11100) (by omega)
    rw [show 11100 + (11117 - 11100) = 11117 by omega, count_11100] at this
    rw [this]; exact by decide
  have h1 : prime 1347 = 11117 := by
    change Nat.nth Nat.Prime (1347 - 1) = 11117
    rw [show 1347 - 1 = 1346 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1347 + 1) = 11119 :=
    nth_of_consec 11117 11119 1346 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1347, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 22236 [2, 2, 3, 17, 109] (by decide) (by decide)]
  norm_num
private lemma wit_136 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 136 := by
  have hc1 : Nat.count Nat.Prime 251 = 53 := by
    have := count_add_eq 200 (251 - 200) (by omega)
    rw [show 200 + (251 - 200) = 251 by omega, count_200] at this
    rw [this]; exact by decide
  have h1 : prime 54 = 251 := by
    change Nat.nth Nat.Prime (54 - 1) = 251
    rw [show 54 - 1 = 53 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (54 + 1) = 257 :=
    nth_of_consec 251 257 53 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨54, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 508 [2, 2, 127] (by decide) (by decide)]
  norm_num
private lemma wit_137 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 137 := by
  have hc1 : Nat.count Nat.Prime 9473 = 1173 := by
    have := count_add_eq 9400 (9473 - 9400) (by omega)
    rw [show 9400 + (9473 - 9400) = 9473 by omega, count_9400] at this
    rw [this]; exact by decide
  have h1 : prime 1174 = 9473 := by
    change Nat.nth Nat.Prime (1174 - 1) = 9473
    rw [show 1174 - 1 = 1173 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1174 + 1) = 9479 :=
    nth_of_consec 9473 9479 1173 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1174, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 18952 [2, 2, 2, 23, 103] (by decide) (by decide)]
  norm_num
private lemma wit_138 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 138 := by
  have hc1 : Nat.count Nat.Prime 12941 = 1540 := by
    have := count_add_eq 12900 (12941 - 12900) (by omega)
    rw [show 12900 + (12941 - 12900) = 12941 by omega, count_12900] at this
    rw [this]; exact by decide
  have h1 : prime 1541 = 12941 := by
    change Nat.nth Nat.Prime (1541 - 1) = 12941
    rw [show 1541 - 1 = 1540 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1541 + 1) = 12953 :=
    nth_of_consec 12941 12953 1540 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1541, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 25894 [2, 11, 11, 107] (by decide) (by decide)]
  norm_num
private lemma wit_139 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 139 := by
  have hc1 : Nat.count Nat.Prime 14821 = 1735 := by
    have := count_add_eq 14800 (14821 - 14800) (by omega)
    rw [show 14800 + (14821 - 14800) = 14821 by omega, count_14800] at this
    rw [this]; exact by decide
  have h1 : prime 1736 = 14821 := by
    change Nat.nth Nat.Prime (1736 - 1) = 14821
    rw [show 1736 - 1 = 1735 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1736 + 1) = 14827 :=
    nth_of_consec 14821 14827 1735 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1736, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 29648 [2, 2, 2, 2, 17, 109] (by decide) (by decide)]
  norm_num
private lemma wit_140 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 140 := by
  have hc1 : Nat.count Nat.Prime 1013 = 169 := by
    have := count_add_eq 1000 (1013 - 1000) (by omega)
    rw [show 1000 + (1013 - 1000) = 1013 by omega, count_1000] at this
    rw [this]; exact by decide
  have h1 : prime 170 = 1013 := by
    change Nat.nth Nat.Prime (170 - 1) = 1013
    rw [show 170 - 1 = 169 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (170 + 1) = 1019 :=
    nth_of_consec 1013 1019 169 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨170, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 2032 [2, 2, 2, 2, 127] (by decide) (by decide)]
  norm_num
private lemma wit_141 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 141 := by
  have hc1 : Nat.count Nat.Prime 4177 = 573 := by
    have := count_add_eq 4100 (4177 - 4100) (by omega)
    rw [show 4100 + (4177 - 4100) = 4177 by omega, count_4100] at this
    rw [this]; exact by decide
  have h1 : prime 574 = 4177 := by
    change Nat.nth Nat.Prime (574 - 1) = 4177
    rw [show 574 - 1 = 573 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (574 + 1) = 4201 :=
    nth_of_consec 4177 4201 573 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨574, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 24 [2, 2, 2, 3] (by decide) (by decide),
      sopfr_of_list 8378 [2, 59, 71] (by decide) (by decide)]
  norm_num
private lemma wit_142 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 142 := by
  have hc1 : Nat.count Nat.Prime 389 = 76 := by
    have := count_add_eq 300 (389 - 300) (by omega)
    rw [show 300 + (389 - 300) = 389 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 77 = 389 := by
    change Nat.nth Nat.Prime (77 - 1) = 389
    rw [show 77 - 1 = 76 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (77 + 1) = 397 :=
    nth_of_consec 389 397 76 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨77, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 786 [2, 3, 131] (by decide) (by decide)]
  norm_num
private lemma wit_143 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 143 := by
  have hc1 : Nat.count Nat.Prime 17321 = 1990 := by
    have := count_add_eq 17300 (17321 - 17300) (by omega)
    rw [show 17300 + (17321 - 17300) = 17321 by omega, count_17300] at this
    rw [this]; exact by decide
  have h1 : prime 1991 = 17321 := by
    change Nat.nth Nat.Prime (1991 - 1) = 17321
    rw [show 1991 - 1 = 1990 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1991 + 1) = 17327 :=
    nth_of_consec 17321 17327 1990 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1991, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 34648 [2, 2, 2, 61, 71] (by decide) (by decide)]
  norm_num
private lemma wit_144 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 144 := by
  have hc1 : Nat.count Nat.Prime 28813 = 3137 := by
    have := count_add_eq 28800 (28813 - 28800) (by omega)
    rw [show 28800 + (28813 - 28800) = 28813 by omega, count_28800] at this
    rw [this]; exact by decide
  have h1 : prime 3138 = 28813 := by
    change Nat.nth Nat.Prime (3138 - 1) = 28813
    rw [show 3138 - 1 = 3137 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (3138 + 1) = 28817 :=
    nth_of_consec 28813 28817 3137 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨3138, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 57630 [2, 3, 5, 17, 113] (by decide) (by decide)]
  norm_num
private lemma wit_145 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 145 := by
  have hc1 : Nat.count Nat.Prime 2663 = 385 := by
    have := count_add_eq 2600 (2663 - 2600) (by omega)
    rw [show 2600 + (2663 - 2600) = 2663 by omega, count_2600] at this
    rw [this]; exact by decide
  have h1 : prime 386 = 2663 := by
    change Nat.nth Nat.Prime (386 - 1) = 2663
    rw [show 386 - 1 = 385 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (386 + 1) = 2671 :=
    nth_of_consec 2663 2671 385 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨386, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 5334 [2, 3, 7, 127] (by decide) (by decide)]
  norm_num
private lemma wit_146 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 146 := by
  have hc1 : Nat.count Nat.Prime 271 = 57 := by
    have := count_add_eq 200 (271 - 200) (by omega)
    rw [show 200 + (271 - 200) = 271 by omega, count_200] at this
    rw [this]; exact by decide
  have h1 : prime 58 = 271 := by
    change Nat.nth Nat.Prime (58 - 1) = 271
    rw [show 58 - 1 = 57 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (58 + 1) = 277 :=
    nth_of_consec 271 277 57 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨58, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 548 [2, 2, 137] (by decide) (by decide)]
  norm_num
private lemma wit_147 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 147 := by
  have hc1 : Nat.count Nat.Prime 2749 = 400 := by
    have := count_add_eq 2700 (2749 - 2700) (by omega)
    rw [show 2700 + (2749 - 2700) = 2749 by omega, count_2700] at this
    rw [this]; exact by decide
  have h1 : prime 401 = 2749 := by
    change Nat.nth Nat.Prime (401 - 1) = 2749
    rw [show 401 - 1 = 400 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (401 + 1) = 2753 :=
    nth_of_consec 2749 2753 400 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨401, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 5502 [2, 3, 7, 131] (by decide) (by decide)]
  norm_num
private lemma wit_148 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 148 := by
  have hc1 : Nat.count Nat.Prime 8887 = 1106 := by
    have := count_add_eq 8800 (8887 - 8800) (by omega)
    rw [show 8800 + (8887 - 8800) = 8887 by omega, count_8800] at this
    rw [this]; exact by decide
  have h1 : prime 1107 = 8887 := by
    change Nat.nth Nat.Prime (1107 - 1) = 8887
    rw [show 1107 - 1 = 1106 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1107 + 1) = 8893 :=
    nth_of_consec 8887 8893 1106 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1107, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 17780 [2, 2, 5, 7, 127] (by decide) (by decide)]
  norm_num
private lemma wit_149 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 149 := by
  have hc1 : Nat.count Nat.Prime 12641 = 1509 := by
    have := count_add_eq 12600 (12641 - 12600) (by omega)
    rw [show 12600 + (12641 - 12600) = 12641 by omega, count_12600] at this
    rw [this]; exact by decide
  have h1 : prime 1510 = 12641 := by
    change Nat.nth Nat.Prime (1510 - 1) = 12641
    rw [show 1510 - 1 = 1509 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1510 + 1) = 12647 :=
    nth_of_consec 12641 12647 1509 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1510, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 25288 [2, 2, 2, 29, 109] (by decide) (by decide)]
  norm_num
private lemma wit_150 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 150 := by
  have hc1 : Nat.count Nat.Prime 1667 = 261 := by
    have := count_add_eq 1600 (1667 - 1600) (by omega)
    rw [show 1600 + (1667 - 1600) = 1667 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 262 = 1667 := by
    change Nat.nth Nat.Prime (262 - 1) = 1667
    rw [show 262 - 1 = 261 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (262 + 1) = 1669 :=
    nth_of_consec 1667 1669 261 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨262, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 3336 [2, 2, 2, 3, 139] (by decide) (by decide)]
  norm_num
private lemma wit_151 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 151 := by
  have hc1 : Nat.count Nat.Prime 1367 = 218 := by
    have := count_add_eq 1300 (1367 - 1300) (by omega)
    rw [show 1300 + (1367 - 1300) = 1367 by omega, count_1300] at this
    rw [this]; exact by decide
  have h1 : prime 219 = 1367 := by
    change Nat.nth Nat.Prime (219 - 1) = 1367
    rw [show 219 - 1 = 218 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (219 + 1) = 1373 :=
    nth_of_consec 1367 1373 218 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨219, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 2740 [2, 2, 5, 137] (by decide) (by decide)]
  norm_num
private lemma wit_152 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 152 := by
  have hc1 : Nat.count Nat.Prime 3697 = 515 := by
    have := count_add_eq 3600 (3697 - 3600) (by omega)
    rw [show 3600 + (3697 - 3600) = 3697 by omega, count_3600] at this
    rw [this]; exact by decide
  have h1 : prime 516 = 3697 := by
    change Nat.nth Nat.Prime (516 - 1) = 3697
    rw [show 516 - 1 = 515 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (516 + 1) = 3701 :=
    nth_of_consec 3697 3701 515 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨516, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 7398 [2, 3, 3, 3, 137] (by decide) (by decide)]
  norm_num
private lemma wit_153 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 153 := by
  have hc1 : Nat.count Nat.Prime 829 = 144 := by
    have := count_add_eq 800 (829 - 800) (by omega)
    rw [show 800 + (829 - 800) = 829 by omega, count_800] at this
    rw [this]; exact by decide
  have h1 : prime 145 = 829 := by
    change Nat.nth Nat.Prime (145 - 1) = 829
    rw [show 145 - 1 = 144 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (145 + 1) = 839 :=
    nth_of_consec 829 839 144 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨145, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 1668 [2, 2, 3, 139] (by decide) (by decide)]
  norm_num
private lemma wit_154 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 154 := by
  have hc1 : Nat.count Nat.Prime 7853 = 991 := by
    have := count_add_eq 7800 (7853 - 7800) (by omega)
    rw [show 7800 + (7853 - 7800) = 7853 by omega, count_7800] at this
    rw [this]; exact by decide
  have h1 : prime 992 = 7853 := by
    change Nat.nth Nat.Prime (992 - 1) = 7853
    rw [show 992 - 1 = 991 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (992 + 1) = 7867 :=
    nth_of_consec 7853 7867 991 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨992, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide),
      sopfr_of_list 15720 [2, 2, 2, 3, 5, 131] (by decide) (by decide)]
  norm_num
private lemma wit_155 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 155 := by
  have hc1 : Nat.count Nat.Prime 6473 = 839 := by
    have := count_add_eq 6400 (6473 - 6400) (by omega)
    rw [show 6400 + (6473 - 6400) = 6473 by omega, count_6400] at this
    rw [this]; exact by decide
  have h1 : prime 840 = 6473 := by
    change Nat.nth Nat.Prime (840 - 1) = 6473
    rw [show 840 - 1 = 839 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (840 + 1) = 6481 :=
    nth_of_consec 6473 6481 839 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨840, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 12954 [2, 3, 17, 127] (by decide) (by decide)]
  norm_num
private lemma wit_156 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 156 := by
  have hc1 : Nat.count Nat.Prime 1381 = 220 := by
    have := count_add_eq 1300 (1381 - 1300) (by omega)
    rw [show 1300 + (1381 - 1300) = 1381 by omega, count_1300] at this
    rw [this]; exact by decide
  have h1 : prime 221 = 1381 := by
    change Nat.nth Nat.Prime (221 - 1) = 1381
    rw [show 221 - 1 = 220 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (221 + 1) = 1399 :=
    nth_of_consec 1381 1399 220 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨221, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 18 [2, 3, 3] (by decide) (by decide),
      sopfr_of_list 2780 [2, 2, 5, 139] (by decide) (by decide)]
  norm_num
private lemma wit_157 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 157 := by
  have hc1 : Nat.count Nat.Prime 4451 = 604 := by
    have := count_add_eq 4400 (4451 - 4400) (by omega)
    rw [show 4400 + (4451 - 4400) = 4451 by omega, count_4400] at this
    rw [this]; exact by decide
  have h1 : prime 605 = 4451 := by
    change Nat.nth Nat.Prime (605 - 1) = 4451
    rw [show 605 - 1 = 604 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (605 + 1) = 4457 :=
    nth_of_consec 4451 4457 604 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨605, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 8908 [2, 2, 17, 131] (by decide) (by decide)]
  norm_num
private lemma wit_158 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 158 := by
  have hc1 : Nat.count Nat.Prime 5749 = 756 := by
    have := count_add_eq 5700 (5749 - 5700) (by omega)
    rw [show 5700 + (5749 - 5700) = 5749 by omega, count_5700] at this
    rw [this]; exact by decide
  have h1 : prime 757 = 5749 := by
    change Nat.nth Nat.Prime (757 - 1) = 5749
    rw [show 757 - 1 = 756 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (757 + 1) = 5779 :=
    nth_of_consec 5749 5779 756 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨757, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 30 [2, 3, 5] (by decide) (by decide),
      sopfr_of_list 11528 [2, 2, 2, 11, 131] (by decide) (by decide)]
  norm_num
private lemma wit_159 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 159 := by
  have hc1 : Nat.count Nat.Prime 41269 = 4321 := by
    have := count_add_eq 41200 (41269 - 41200) (by omega)
    rw [show 41200 + (41269 - 41200) = 41269 by omega, count_41200] at this
    rw [this]; exact by decide
  have h1 : prime 4322 = 41269 := by
    change Nat.nth Nat.Prime (4322 - 1) = 41269
    rw [show 4322 - 1 = 4321 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (4322 + 1) = 41281 :=
    nth_of_consec 41269 41281 4321 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨4322, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 82550 [2, 5, 5, 13, 127] (by decide) (by decide)]
  norm_num
private lemma wit_160 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 160 := by
  have hc1 : Nat.count Nat.Prime 593 = 107 := by
    have := count_add_eq 500 (593 - 500) (by omega)
    rw [show 500 + (593 - 500) = 593 by omega, count_500] at this
    rw [this]; exact by decide
  have h1 : prime 108 = 593 := by
    change Nat.nth Nat.Prime (108 - 1) = 593
    rw [show 108 - 1 = 107 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (108 + 1) = 599 :=
    nth_of_consec 593 599 107 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨108, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 1192 [2, 2, 2, 149] (by decide) (by decide)]
  norm_num
private lemma wit_161 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 161 := by
  have hc1 : Nat.count Nat.Prime 4583 = 619 := by
    have := count_add_eq 4500 (4583 - 4500) (by omega)
    rw [show 4500 + (4583 - 4500) = 4583 by omega, count_4500] at this
    rw [this]; exact by decide
  have h1 : prime 620 = 4583 := by
    change Nat.nth Nat.Prime (620 - 1) = 4583
    rw [show 620 - 1 = 619 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (620 + 1) = 4591 :=
    nth_of_consec 4583 4591 619 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨620, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 9174 [2, 3, 11, 139] (by decide) (by decide)]
  norm_num
private lemma wit_162 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 162 := by
  have hc1 : Nat.count Nat.Prime 449 = 86 := by
    have := count_add_eq 400 (449 - 400) (by omega)
    rw [show 400 + (449 - 400) = 449 by omega, count_400] at this
    rw [this]; exact by decide
  have h1 : prime 87 = 449 := by
    change Nat.nth Nat.Prime (87 - 1) = 449
    rw [show 87 - 1 = 86 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (87 + 1) = 457 :=
    nth_of_consec 449 457 86 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨87, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide),
      sopfr_of_list 906 [2, 3, 151] (by decide) (by decide)]
  norm_num
private lemma wit_163 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 163 := by
  have hc1 : Nat.count Nat.Prime 11783 = 1411 := by
    have := count_add_eq 11700 (11783 - 11700) (by omega)
    rw [show 11700 + (11783 - 11700) = 11783 by omega, count_11700] at this
    rw [this]; exact by decide
  have h1 : prime 1412 = 11783 := by
    change Nat.nth Nat.Prime (1412 - 1) = 11783
    rw [show 1412 - 1 = 1411 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1412 + 1) = 11789 :=
    nth_of_consec 11783 11789 1411 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1412, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 23572 [2, 2, 71, 83] (by decide) (by decide)]
  norm_num
private lemma wit_164 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 164 := by
  have hc1 : Nat.count Nat.Prime 8893 = 1107 := by
    have := count_add_eq 8800 (8893 - 8800) (by omega)
    rw [show 8800 + (8893 - 8800) = 8893 by omega, count_8800] at this
    rw [this]; exact by decide
  have h1 : prime 1108 = 8893 := by
    change Nat.nth Nat.Prime (1108 - 1) = 8893
    rw [show 1108 - 1 = 1107 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1108 + 1) = 8923 :=
    nth_of_consec 8893 8923 1107 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1108, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 30 [2, 3, 5] (by decide) (by decide),
      sopfr_of_list 17816 [2, 2, 2, 17, 131] (by decide) (by decide)]
  norm_num
private lemma wit_165 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 165 := by
  have hc1 : Nat.count Nat.Prime 4723 = 636 := by
    have := count_add_eq 4700 (4723 - 4700) (by omega)
    rw [show 4700 + (4723 - 4700) = 4723 by omega, count_4700] at this
    rw [this]; exact by decide
  have h1 : prime 637 = 4723 := by
    change Nat.nth Nat.Prime (637 - 1) = 4723
    rw [show 637 - 1 = 636 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (637 + 1) = 4729 :=
    nth_of_consec 4723 4729 636 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨637, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 9452 [2, 2, 17, 139] (by decide) (by decide)]
  norm_num
private lemma wit_166 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 166 := by
  have hc1 : Nat.count Nat.Prime 9029 = 1121 := by
    have := count_add_eq 9000 (9029 - 9000) (by omega)
    rw [show 9000 + (9029 - 9000) = 9029 by omega, count_9000] at this
    rw [this]; exact by decide
  have h1 : prime 1122 = 9029 := by
    change Nat.nth Nat.Prime (1122 - 1) = 9029
    rw [show 1122 - 1 = 1121 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1122 + 1) = 9041 :=
    nth_of_consec 9029 9041 1121 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1122, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 18070 [2, 5, 13, 139] (by decide) (by decide)]
  norm_num
private lemma wit_167 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 167 := by
  have hc1 : Nat.count Nat.Prime 3571 = 499 := by
    have := count_add_eq 3500 (3571 - 3500) (by omega)
    rw [show 3500 + (3571 - 3500) = 3571 by omega, count_3500] at this
    rw [this]; exact by decide
  have h1 : prime 500 = 3571 := by
    change Nat.nth Nat.Prime (500 - 1) = 3571
    rw [show 500 - 1 = 499 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (500 + 1) = 3581 :=
    nth_of_consec 3571 3581 499 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨500, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 7152 [2, 2, 2, 2, 3, 149] (by decide) (by decide)]
  norm_num
private lemma wit_168 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 168 := by
  have hc1 : Nat.count Nat.Prime 9533 = 1179 := by
    have := count_add_eq 9500 (9533 - 9500) (by omega)
    rw [show 9500 + (9533 - 9500) = 9533 by omega, count_9500] at this
    rw [this]; exact by decide
  have h1 : prime 1180 = 9533 := by
    change Nat.nth Nat.Prime (1180 - 1) = 9533
    rw [show 1180 - 1 = 1179 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1180 + 1) = 9539 :=
    nth_of_consec 9533 9539 1179 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1180, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 19072 [2, 2, 2, 2, 2, 2, 2, 149] (by decide) (by decide)]
  norm_num
private lemma wit_169 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 169 := by
  have hc1 : Nat.count Nat.Prime 3121 = 444 := by
    have := count_add_eq 3100 (3121 - 3100) (by omega)
    rw [show 3100 + (3121 - 3100) = 3121 by omega, count_3100] at this
    rw [this]; exact by decide
  have h1 : prime 445 = 3121 := by
    change Nat.nth Nat.Prime (445 - 1) = 3121
    rw [show 445 - 1 = 444 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (445 + 1) = 3137 :=
    nth_of_consec 3121 3137 444 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨445, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 16 [2, 2, 2, 2] (by decide) (by decide),
      sopfr_of_list 6258 [2, 3, 7, 149] (by decide) (by decide)]
  norm_num
private lemma wit_170 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 170 := by
  have hc1 : Nat.count Nat.Prime 3767 = 523 := by
    have := count_add_eq 3700 (3767 - 3700) (by omega)
    rw [show 3700 + (3767 - 3700) = 3767 by omega, count_3700] at this
    rw [this]; exact by decide
  have h1 : prime 524 = 3767 := by
    change Nat.nth Nat.Prime (524 - 1) = 3767
    rw [show 524 - 1 = 523 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (524 + 1) = 3769 :=
    nth_of_consec 3767 3769 523 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨524, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 7536 [2, 2, 2, 2, 3, 157] (by decide) (by decide)]
  norm_num
private lemma wit_171 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 171 := by
  have hc1 : Nat.count Nat.Prime 3191 = 451 := by
    have := count_add_eq 3100 (3191 - 3100) (by omega)
    rw [show 3100 + (3191 - 3100) = 3191 by omega, count_3100] at this
    rw [this]; exact by decide
  have h1 : prime 452 = 3191 := by
    change Nat.nth Nat.Prime (452 - 1) = 3191
    rw [show 452 - 1 = 451 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (452 + 1) = 3203 :=
    nth_of_consec 3191 3203 451 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨452, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 6394 [2, 23, 139] (by decide) (by decide)]
  norm_num
private lemma wit_172 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 172 := by
  have hc1 : Nat.count Nat.Prime 487 = 92 := by
    have := count_add_eq 400 (487 - 400) (by omega)
    rw [show 400 + (487 - 400) = 487 by omega, count_400] at this
    rw [this]; exact by decide
  have h1 : prime 93 = 487 := by
    change Nat.nth Nat.Prime (93 - 1) = 487
    rw [show 93 - 1 = 92 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (93 + 1) = 491 :=
    nth_of_consec 487 491 92 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨93, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 978 [2, 3, 163] (by decide) (by decide)]
  norm_num
private lemma wit_173 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 173 := by
  have hc1 : Nat.count Nat.Prime 1879 = 288 := by
    have := count_add_eq 1800 (1879 - 1800) (by omega)
    rw [show 1800 + (1879 - 1800) = 1879 by omega, count_1800] at this
    rw [this]; exact by decide
  have h1 : prime 289 = 1879 := by
    change Nat.nth Nat.Prime (289 - 1) = 1879
    rw [show 289 - 1 = 288 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (289 + 1) = 1889 :=
    nth_of_consec 1879 1889 288 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨289, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide),
      sopfr_of_list 3768 [2, 2, 2, 3, 157] (by decide) (by decide)]
  norm_num
private lemma wit_174 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 174 := by
  have hc1 : Nat.count Nat.Prime 14947 = 1749 := by
    have := count_add_eq 14900 (14947 - 14900) (by omega)
    rw [show 14900 + (14947 - 14900) = 14947 by omega, count_14900] at this
    rw [this]; exact by decide
  have h1 : prime 1750 = 14947 := by
    change Nat.nth Nat.Prime (1750 - 1) = 14947
    rw [show 1750 - 1 = 1749 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1750 + 1) = 14951 :=
    nth_of_consec 14947 14951 1749 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1750, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 29898 [2, 3, 3, 11, 151] (by decide) (by decide)]
  norm_num
private lemma wit_175 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 175 := by
  have hc1 : Nat.count Nat.Prime 2503 = 367 := by
    have := count_add_eq 2500 (2503 - 2500) (by omega)
    rw [show 2500 + (2503 - 2500) = 2503 by omega, count_2500] at this
    rw [this]; exact by decide
  have h1 : prime 368 = 2503 := by
    change Nat.nth Nat.Prime (368 - 1) = 2503
    rw [show 368 - 1 = 367 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (368 + 1) = 2521 :=
    nth_of_consec 2503 2521 367 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨368, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 18 [2, 3, 3] (by decide) (by decide),
      sopfr_of_list 5024 [2, 2, 2, 2, 2, 157] (by decide) (by decide)]
  norm_num
private lemma wit_176 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 176 := by
  have hc1 : Nat.count Nat.Prime 331 = 66 := by
    have := count_add_eq 300 (331 - 300) (by omega)
    rw [show 300 + (331 - 300) = 331 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 67 = 331 := by
    change Nat.nth Nat.Prime (67 - 1) = 331
    rw [show 67 - 1 = 66 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (67 + 1) = 337 :=
    nth_of_consec 331 337 66 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨67, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 668 [2, 2, 167] (by decide) (by decide)]
  norm_num
private lemma wit_177 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 177 := by
  have hc1 : Nat.count Nat.Prime 5867 = 771 := by
    have := count_add_eq 5800 (5867 - 5800) (by omega)
    rw [show 5800 + (5867 - 5800) = 5867 by omega, count_5800] at this
    rw [this]; exact by decide
  have h1 : prime 772 = 5867 := by
    change Nat.nth Nat.Prime (772 - 1) = 5867
    rw [show 772 - 1 = 771 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (772 + 1) = 5869 :=
    nth_of_consec 5867 5869 771 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨772, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide),
      sopfr_of_list 11736 [2, 2, 2, 3, 3, 163] (by decide) (by decide)]
  norm_num
private lemma wit_178 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 178 := by
  have hc1 : Nat.count Nat.Prime 10987 = 1333 := by
    have := count_add_eq 10900 (10987 - 10900) (by omega)
    rw [show 10900 + (10987 - 10900) = 10987 by omega, count_10900] at this
    rw [this]; exact by decide
  have h1 : prime 1334 = 10987 := by
    change Nat.nth Nat.Prime (1334 - 1) = 10987
    rw [show 1334 - 1 = 1333 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1334 + 1) = 10993 :=
    nth_of_consec 10987 10993 1333 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1334, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide),
      sopfr_of_list 21980 [2, 2, 5, 7, 157] (by decide) (by decide)]
  norm_num
private lemma wit_179 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 179 := by
  have hc1 : Nat.count Nat.Prime 35323 = 3762 := by
    have := count_add_eq 35300 (35323 - 35300) (by omega)
    rw [show 35300 + (35323 - 35300) = 35323 by omega, count_35300] at this
    rw [this]; exact by decide
  have h1 : prime 3763 = 35323 := by
    change Nat.nth Nat.Prime (3763 - 1) = 35323
    rw [show 3763 - 1 = 3762 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (3763 + 1) = 35327 :=
    nth_of_consec 35323 35327 3762 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨3763, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide),
      sopfr_of_list 70650 [2, 3, 3, 5, 5, 157] (by decide) (by decide)]
  norm_num
private lemma wit_180 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 180 := by
  have hc1 : Nat.count Nat.Prime 12659 = 1512 := by
    have := count_add_eq 12600 (12659 - 12600) (by omega)
    rw [show 12600 + (12659 - 12600) = 12659 by omega, count_12600] at this
    rw [this]; exact by decide
  have h1 : prime 1513 = 12659 := by
    change Nat.nth Nat.Prime (1513 - 1) = 12659
    rw [show 1513 - 1 = 1512 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (1513 + 1) = 12671 :=
    nth_of_consec 12659 12671 1512 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨1513, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide),
      sopfr_of_list 25330 [2, 5, 17, 149] (by decide) (by decide)]
  norm_num

theorem OMA.solution : OMA.R_oeis_a069482_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  interval_cases m
  · exact wit_91
  · exact wit_92
  · exact wit_93
  · exact wit_94
  · exact wit_95
  · exact wit_96
  · exact wit_97
  · exact wit_98
  · exact wit_99
  · exact wit_100
  · exact wit_101
  · exact wit_102
  · exact wit_103
  · exact wit_104
  · exact wit_105
  · exact wit_106
  · exact wit_107
  · exact wit_108
  · exact wit_109
  · exact wit_110
  · exact wit_111
  · exact wit_112
  · exact wit_113
  · exact wit_114
  · exact wit_115
  · exact wit_116
  · exact wit_117
  · exact wit_118
  · exact wit_119
  · exact wit_120
  · exact wit_121
  · exact wit_122
  · exact wit_123
  · exact wit_124
  · exact wit_125
  · exact wit_126
  · exact wit_127
  · exact wit_128
  · exact wit_129
  · exact wit_130
  · exact wit_131
  · exact wit_132
  · exact wit_133
  · exact wit_134
  · exact wit_135
  · exact wit_136
  · exact wit_137
  · exact wit_138
  · exact wit_139
  · exact wit_140
  · exact wit_141
  · exact wit_142
  · exact wit_143
  · exact wit_144
  · exact wit_145
  · exact wit_146
  · exact wit_147
  · exact wit_148
  · exact wit_149
  · exact wit_150
  · exact wit_151
  · exact wit_152
  · exact wit_153
  · exact wit_154
  · exact wit_155
  · exact wit_156
  · exact wit_157
  · exact wit_158
  · exact wit_159
  · exact wit_160
  · exact wit_161
  · exact wit_162
  · exact wit_163
  · exact wit_164
  · exact wit_165
  · exact wit_166
  · exact wit_167
  · exact wit_168
  · exact wit_169
  · exact wit_170
  · exact wit_171
  · exact wit_172
  · exact wit_173
  · exact wit_174
  · exact wit_175
  · exact wit_176
  · exact wit_177
  · exact wit_178
  · exact wit_179
  · exact wit_180
