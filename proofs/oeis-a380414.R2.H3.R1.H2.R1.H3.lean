import OMAReductions.R_oeis_a380414_R2_H3_R1_H2_R1

-- Totient checker adapted from oeis-a380414.R2.H2 with primes through 1049.
namespace TraceJ3
private def getJ (s i : ℕ) : ℕ := (s / 2097152^i) % 2097152

private def InJ (s x : ℕ) : Prop := ∃ i, getJ s i = x + 1

private def Link (xs : List ℕ) (s d : ℕ) : Prop :=
  ∀ x, InJ s x → InJ d (xs.foldr (fun i y => (i+y).totient) x)

private theorem beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble (Nat.mul d d) p with
    | false => true
    | true =>
      match Nat.beq (Nat.mod p d) 0 with
      | true => false
      | false => noDivFrom p fuel (Nat.add d 1)

private theorem noDivFrom_spec (p fuel d : ℕ) (h : noDivFrom p fuel d = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    cases hle : Nat.ble (Nat.mul d d) p with
    | false =>
      have hgt : p < d * d := ble_false hle
      intro k hk1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    | true =>
      rw [hle] at h
      cases hmod : Nat.beq (Nat.mod p d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h
        have hne : p % d ≠ 0 := beq_false hmod
        intro k hk1 hk2 hsq hdvd
        by_cases hkd : k = d
        · subst hkd
          exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private theorem noDivFrom_of_prime (p fuel d : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivFrom p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    simp only [noDivFrom]
    cases hle : Nat.ble (Nat.mul d d) p with
    | false => rfl
    | true =>
      have hsq : d * d ≤ p := ble_true hle
      have hne : p % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hlt : d < p := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
      have hbf : Nat.beq (Nat.mod p d) 0 = false := by
        cases hm : Nat.beq (Nat.mod p d) 0 with
        | false => rfl
        | true => exact absurd (beq_true hm) hne
      rw [hbf]
      exact ih (d + 1) (by omega)

private theorem small_prime_500 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 1100)
    (hnd : noDivFrom p 34 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 34 := by nlinarith
  exact noDivFrom_spec p 34 2 hnd p.minFac hm2 hmlt hmsq hmdvd

private def allBin (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | d + 1, lo, len =>
    let half := 2 ^ d
    if len ≤ half then allBin f d lo len
    else allBin f d lo half && allBin f d (lo + half) (len - half)

private theorem allBin_true (f : ℕ → Bool) (d lo len : ℕ) (hlen : len ≤ 2 ^ d)
    (h : allBin f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    intro x hx1 hx2
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa [allBin] using h
  | succ d ih =>
    simp only [allBin] at h
    split_ifs at h with hle
    · exact ih lo len hle h
    · simp only [Bool.and_eq_true] at h
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      intro x hx1 hx2
      by_cases hx : x < lo + 2 ^ d
      · exact ih lo (2 ^ d) le_rfl h.1 x hx1 hx
      · exact ih (lo + 2 ^ d) (len - 2 ^ d) (by omega) h.2 x (by omega) (by omega)

private def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => divOut p fuel (Nat.div n p)
    | false => n

private theorem divOut_eq_one (p fuel n : ℕ) (h : divOut p fuel n = 1) :
    ∃ k, n = p ^ k := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [divOut] using h⟩
  | succ fuel ih =>
    simp only [divOut] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      rcases ih (n / p) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      rw [pow_succ', ← hk, Nat.mul_div_cancel' hdvd]
    | false =>
      rw [hmod] at h
      exact ⟨0, by simpa using h⟩

private theorem divOut_pow (p fuel k : ℕ) (hp : 2 ≤ p) (hk : k ≤ fuel) :
    divOut p fuel (p ^ k) = 1 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [pow_zero, divOut]
      have hmod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      cases hm : Nat.beq (Nat.mod 1 p) 0 with
      | false => rfl
      | true => exact absurd (beq_true hm) hmod
    | succ k =>
      simp only [divOut]
      have hmod : Nat.mod (p ^ (k + 1)) p = 0 := by
        change p ^ (k + 1) % p = 0
        rw [pow_succ', Nat.mul_mod_right]
      rw [hmod]
      have hdiv : Nat.div (p ^ (k + 1)) p = p ^ k := by
        change p ^ (k + 1) / p = p ^ k
        rw [pow_succ', Nat.mul_div_right _ (by omega)]
      rw [hdiv]
      exact ih k (by omega)

private theorem divOut_dvd_and_not_dvd (p fuel n : ℕ) (hp : 2 ≤ p) (hn : n < 2 ^ fuel) :
    divOut p fuel n ∣ n ∧ (n ≠ 0 → ¬ (p ∣ divOut p fuel n)) ∧
    ∃ k, n = p ^ k * divOut p fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨dvd_refl 0, fun h => absurd rfl h, 0, by simp [divOut]⟩
  | succ fuel ih =>
    simp only [divOut]
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      have hlt : n / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        omega
      rcases ih (n / p) hlt with ⟨h1, h2, k, hk⟩
      refine ⟨dvd_trans h1 (Nat.div_dvd_of_dvd hdvd), fun hn0 => ?_, k + 1, ?_⟩
      · apply h2
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hn0 this.symm
      · calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * divOut p fuel (n / p)) := congrArg (p * ·) hk
          _ = p ^ (k + 1) * divOut p fuel (n / p) := by rw [pow_succ', mul_assoc]
    | false =>
      refine ⟨dvd_refl n, fun _ hdvd => beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

-- Fast totient: zero-pair common path + direct Nat primitives + match Bool

private def medPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049]

private def P_med : ℕ := 115152468760320515769008070192833165991727824622651209096639392163854641560343801035705995648619936751309038568263867383750948812059530242762066088952116072715705076033080702729742614524456848033093041398900131119526125515747704891238889141735884298263133882647030768084020538748747365329176753482157764262091183470551753853149148274371429200442599108816549080969103486572174160377108990873357756770275284223889234929764521568487204852729

private theorem P_med_eq : P_med = medPrimes.prod := by decide +kernel

private theorem medPrimes_check :
    medPrimes.all (fun p => 11 ≤ p && p < 1100 && noDivFrom p 34 2) = true := by decide +kernel

private theorem medPrimes_prime : ∀ p ∈ medPrimes, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp medPrimes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p (by omega) h.1.2 h.2

private theorem medPrimes_complete_check :
    allBin (fun p => !(11 ≤ p && noDivFrom p 34 2) || medPrimes.contains p) 11 0 1050 = true := by
  decide +kernel

private theorem prime_11_1050_mem (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 1050) :
    p ∈ medPrimes := by
  have h := allBin_true _ 11 0 1050 (by omega) medPrimes_complete_check p (by omega) (by omega)
  have hnd : noDivFrom p 34 2 = true := noDivFrom_of_prime p 34 2 hp (by omega)
  simp only [hlo, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def isSortedList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => a < b && isSortedList (b :: tl)

private theorem isSortedList_pairwise (l : List ℕ) (h : isSortedList l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      simp only [isSortedList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hx2)

private theorem medPrimes_sorted : medPrimes.Pairwise (· < ·) :=
  isSortedList_pairwise medPrimes (by decide +kernel)

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match Nat.beq b 0 with
    | true => a
    | false => gcdFuel fuel b (Nat.mod a b)

private theorem two_step_mod_lt (a b : ℕ) (hb : 0 < b) (hr : 0 < a % b) :
    2 * (b % (a % b)) < b := by
  have hrb : a % b < b := Nat.mod_lt a hb
  by_cases hhalf : 2 * (a % b) ≤ b
  · have := Nat.mod_lt b hr
    omega
  · have hsub : b % (a % b) = b - a % b := by
      rw [Nat.mod_eq_sub_mod (le_of_lt hrb), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem gcdFuel_eq (k a b : ℕ) (hb : b < 2 ^ k) :
    gcdFuel (2 * k) a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [gcdFuel]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2]
    simp only [gcdFuel]
    cases hb0 : Nat.beq b 0 with
    | true =>
      have := beq_true hb0
      subst this
      simp
    | false =>
      have hbne : b ≠ 0 := beq_false hb0
      cases hr0 : Nat.beq (Nat.mod a b) 0 with
      | true =>
        have hr : a % b = 0 := beq_true hr0
        rw [Nat.gcd_comm, Nat.gcd_rec, hr, Nat.gcd_zero_left]
      | false =>
        have hrne : a % b ≠ 0 := beq_false hr0
        dsimp only
        have hlt : b % (a % b) < 2 ^ k := by
          have hts := two_step_mod_lt a b (by omega) (by omega)
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        change gcdFuel (2 * k) (a % b) (b % (a % b)) = Nat.gcd a b
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        have h2' : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2']

private def stripDiv (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, tmp, res => (tmp, res)
  | fuel + 1, tmp, res =>
    let q := Nat.div tmp p
    match Nat.beq (Nat.mod q p) 0 with
    | true => stripDiv p fuel q (Nat.mul res p)
    | false => (q, Nat.mul res (Nat.sub p 1))

private theorem stripDiv_spec (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    let r := stripDiv p fuel tmp res
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ r.1)) := by
  induction fuel generalizing tmp res with
  | zero =>
    have h0 : tmp = 0 := by omega
    subst h0
    simp [stripDiv]
  | succ fuel ih =>
    simp only [stripDiv]
    cases hmod2 : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | true =>
      have hdvd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hmod2)
      have hlt : tmp / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ih (tmp / p) (res * p) hdvd2 hlt with ⟨htot, hdv, hnd⟩
      dsimp only
      change (stripDiv p fuel (tmp / p) (res * p)).2 * (stripDiv p fuel (tmp / p) (res * p)).1.totient = res * tmp.totient ∧
        (stripDiv p fuel (tmp / p) (res * p)).1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ (stripDiv p fuel (tmp / p) (res * p)).1))
      refine ⟨?_, dvd_trans hdv (Nat.div_dvd_of_dvd hdvd), fun hne0 => ?_⟩
      · rw [htot, mul_assoc, ← Nat.totient_mul_of_prime_of_dvd hp hdvd2, Nat.mul_div_cancel' hdvd]
      · apply hnd
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hne0 this.symm
    | false =>
      have hndvd2 : ¬ (p ∣ tmp / p) := fun h => beq_false hmod2 (Nat.mod_eq_zero_of_dvd h)
      refine ⟨?_, Nat.div_dvd_of_dvd hdvd, fun _ => hndvd2⟩
      change res * (p - 1) * (tmp / p).totient = res * tmp.totient
      rw [mul_assoc, ← Nat.totient_mul_of_prime_of_not_dvd hp hndvd2, Nat.mul_div_cancel' hdvd]

private theorem stripDiv_eq_pow_mul (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 := by
  induction fuel generalizing tmp res with
  | zero => exact ⟨0, by simp [stripDiv]⟩
  | succ fl ihf =>
    simp only [stripDiv]
    cases hm : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | false => exact ⟨1, by rw [pow_one]; exact (Nat.mul_div_cancel' hdvd).symm⟩
    | true =>
      have hd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hm)
      have hlt2 : tmp / p < 2 ^ fl := by
        have hpow : 2 ^ (fl + 1) = 2 * 2 ^ fl := by ring
        have hle2 : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ihf (tmp / p) (res * p) hd2 hlt2 with ⟨m, hm_eq⟩
      refine ⟨m + 1, ?_⟩
      calc tmp = p * (tmp / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ m * (stripDiv p fl (tmp / p) (res * p)).1) := congrArg (p * ·) hm_eq
        _ = p ^ (m + 1) * (stripDiv p fl (tmp / p) (res * p)).1 := by rw [pow_succ', mul_assoc]

private def stripMedFuel (fuel : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], tmp, res, _ => (tmp, res)
  | p :: tl, tmp, res, g =>
    match Nat.beq g 1 with
    | true => (tmp, res)
    | false =>
      match Nat.ble (Nat.mul p p) g with
      | false => stripDiv g fuel tmp res
      | true =>
        match Nat.beq (Nat.mod g p) 0 with
        | true =>
          let r := stripDiv p fuel tmp res
          stripMedFuel fuel tl r.1 r.2 (divOut p fuel (Nat.div g p))
        | false => stripMedFuel fuel tl tmp res g

private theorem stripMedFuel_spec (fuel : ℕ) (l : List ℕ) (tmp res g : ℕ)
    (htmp : tmp < 2 ^ fuel) (htmp0 : tmp ≠ 0) (hg : g < 2 ^ fuel) (hg0 : g ≠ 0)
    (hg_dvd_tmp : g ∣ tmp)
    (hpr : ∀ q ∈ l, q.Prime) (hsorted : l.Pairwise (· < ·))
    (hsub : ∀ q, q.Prime → q ∣ g → q ∈ l) :
    let r := stripMedFuel fuel l tmp res g
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧
    (∀ q, q.Prime → q ∣ g → ¬ (q ∣ r.1)) := by
  induction l generalizing tmp res g with
  | nil =>
    refine ⟨rfl, dvd_refl tmp, fun q hq hdvd => ?_⟩
    exact absurd (hsub q hq hdvd) (by simp)
  | cons p tl ih =>
    simp only [stripMedFuel]
    have hp : p.Prime := hpr p (List.mem_cons_self ..)
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.pairwise_cons] at hsorted
    cases hg1 : Nat.beq g 1 with
    | true =>
      have := beq_true hg1
      subst this
      exact ⟨rfl, dvd_refl tmp, fun q hq hdvd => absurd hdvd hq.not_dvd_one⟩
    | false =>
      have hgne1 : g ≠ 1 := beq_false hg1
      cases hle : Nat.ble (Nat.mul p p) g with
      | false =>
        have hgt : g < p * p := ble_false hle
        have hg_prime : g.Prime := by
          by_contra hnp
          have hmp : g.minFac.Prime := Nat.minFac_prime hgne1
          have hmdvd : g.minFac ∣ g := Nat.minFac_dvd g
          have hmem : g.minFac ∈ p :: tl := hsub g.minFac hmp hmdvd
          have hp_le : p ≤ g.minFac := by
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact le_rfl
            · exact le_of_lt (hsorted.1 _ htl)
          have hmsq : g.minFac * g.minFac ≤ g := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have : p * p ≤ g.minFac * g.minFac := Nat.mul_le_mul hp_le hp_le
          omega
        rcases stripDiv_spec g fuel tmp res hg_prime hg_dvd_tmp htmp with ⟨htot, hdv, hnd⟩
        refine ⟨htot, hdv, fun q hq hqg => ?_⟩
        rcases hg_prime.eq_one_or_self_of_dvd q hqg with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact hnd htmp0
      | true =>
        cases hmod : Nat.beq (Nat.mod g p) 0 with
        | true =>
          have hpg : p ∣ g := Nat.dvd_of_mod_eq_zero (beq_true hmod)
          have hptmp : p ∣ tmp := dvd_trans hpg hg_dvd_tmp
          rcases stripDiv_spec p fuel tmp res hp hptmp htmp with ⟨htot1, hdv1, hnd1⟩
          have hgdiv_lt : g / p < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.div_le_self g p) hg
          have hgdiv_ne0 : g / p ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hpg; rw [h0, mul_zero] at this; exact hg0 this.symm
          rcases divOut_dvd_and_not_dvd p fuel (g / p) hp.two_le hgdiv_lt with ⟨hg'dvd0, hg'nd, k, hgk0⟩
          have hg'dvd : divOut p fuel (g / p) ∣ g := dvd_trans hg'dvd0 (Nat.div_dvd_of_dvd hpg)
          have hgk : g = p ^ (k + 1) * divOut p fuel (g / p) := by
            calc g = p * (g / p) := (Nat.mul_div_cancel' hpg).symm
              _ = p * (p ^ k * divOut p fuel (g / p)) := congrArg (p * ·) hgk0
              _ = p ^ (k + 1) * divOut p fuel (g / p) := by rw [pow_succ', mul_assoc]
          have htmp1_lt : (stripDiv p fuel tmp res).1 < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdv1) htmp
          have htmp1_ne0 : (stripDiv p fuel tmp res).1 ≠ 0 := by
            intro h0; rw [h0] at hdv1; exact htmp0 (Nat.eq_zero_of_zero_dvd hdv1)
          have hg'_lt : divOut p fuel (g / p) < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg'dvd) hg
          have hg'_ne0 : divOut p fuel (g / p) ≠ 0 := by
            intro h0; rw [h0] at hg'dvd; exact hg0 (Nat.eq_zero_of_zero_dvd hg'dvd)
          have hg'_dvd_tmp1 : divOut p fuel (g / p) ∣ (stripDiv p fuel tmp res).1 := by
            have hcop : Nat.Coprime (divOut p fuel (g / p)) p :=
              (hp.coprime_iff_not_dvd.mpr (hg'nd hgdiv_ne0)).symm
            have htmp_eq : ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 :=
              stripDiv_eq_pow_mul p fuel tmp res hp hptmp htmp
            rcases htmp_eq with ⟨m, hm_eq⟩
            have hd_tmp : divOut p fuel (g / p) ∣ p ^ m * (stripDiv p fuel tmp res).1 := by
              rw [← hm_eq]; exact dvd_trans hg'dvd hg_dvd_tmp
            exact (hcop.pow_right m).dvd_of_dvd_mul_left hd_tmp
          have hsub' : ∀ q, q.Prime → q ∣ divOut p fuel (g / p) → q ∈ tl := by
            intro q hq hqg'
            have hmem := hsub q hq (dvd_trans hqg' hg'dvd)
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd hqg' (hg'nd hgdiv_ne0)
            · exact htl
          rcases ih _ _ _ htmp1_lt htmp1_ne0 hg'_lt hg'_ne0 hg'_dvd_tmp1 htl_pr hsorted.2 hsub' with ⟨htot2, hdv2, hnd2⟩
          refine ⟨htot2.trans htot1, dvd_trans hdv2 hdv1, fun q hq hqg => ?_⟩
          by_cases hqp : q = p
          · subst hqp
            intro hq2
            exact hnd1 htmp0 (dvd_trans hq2 hdv2)
          · rw [hgk] at hqg
            rcases hq.dvd_mul.mp hqg with hqp_pow | hqg'
            · have hd1 : q ∣ p := hq.dvd_of_dvd_pow hqp_pow
              rcases hp.eq_one_or_self_of_dvd q hd1 with h1 | h2
              · exact absurd h1 hq.ne_one
              · exact absurd h2 hqp
            · exact hnd2 q hq hqg'
        | false =>
          have hsub' : ∀ q, q.Prime → q ∣ g → q ∈ tl := by
            intro q hq hqg
            have hmem := hsub q hq hqg
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd (Nat.mod_eq_zero_of_dvd hqg) (beq_false hmod)
            · exact htl
          exact ih tmp res g htmp htmp0 hg hg0 hg_dvd_tmp htl_pr hsorted.2 hsub'

private def fastAfter7Aux (fuel gfuel P : ℕ) (l : List ℕ) (tmp res : ℕ) : ℕ :=
  match Nat.beq tmp 1 with
  | true => res
  | false =>
    match Nat.ble 121 tmp with
    | false => Nat.mul res (Nat.sub tmp 1)
    | true =>
      let g := gcdFuel gfuel tmp (Nat.mod P tmp)
      match Nat.beq g 1 with
      | true => Nat.mul res (Nat.sub tmp 1)
      | false =>
        match Nat.ble 121 g with
        | false =>
          let r5 := stripDiv g fuel tmp res
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)
        | true =>
          let r5 := stripMedFuel fuel l tmp res g
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)

private def fastTotientAux (fuel gfuel P : ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
  let (t1, r1) :=
    match Nat.beq (Nat.mod n 2) 0 with
    | true => stripDiv 2 fuel n 1
    | false => (n, 1)
  let (t2, r2) :=
    match Nat.beq (Nat.mod t1 3) 0 with
    | true => stripDiv 3 fuel t1 r1
    | false => (t1, r1)
  let (t3, r3) :=
    match Nat.beq (Nat.mod t2 5) 0 with
    | true => stripDiv 5 fuel t2 r2
    | false => (t2, r2)
  match Nat.beq (Nat.mod t3 7) 0 with
  | true =>
    let r4 := stripDiv 7 fuel t3 r3
    fastAfter7Aux fuel gfuel P l r4.1 r4.2
  | false =>
    fastAfter7Aux fuel gfuel P l t3 r3

-- Fast specialized version with ZERO pair allocation on common path
private def fastAfter7 (tmp res : ℕ) : ℕ := fastAfter7Aux 21 42 P_med medPrimes tmp res

private def fast7 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 7) 0 with
  | true => let r := stripDiv 7 21 tmp res; fastAfter7 r.1 r.2
  | false => fastAfter7 tmp res

private def fast5 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 5) 0 with
  | true => let r := stripDiv 5 21 tmp res; fast7 r.1 r.2
  | false => fast7 tmp res

private def fast3 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 3) 0 with
  | true => let r := stripDiv 3 21 tmp res; fast5 r.1 r.2
  | false => fast5 tmp res

private def fastTotient (n : ℕ) : ℕ :=
  match Nat.beq (Nat.mod n 2) 0 with
  | true => let r := stripDiv 2 21 n 1; fast3 r.1 r.2
  | false => fast3 n 1

private theorem prime_of_no_small_7 (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 121)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm11 : x.minFac < 11 := by nlinarith
  have h2l := hmp.two_le
  interval_cases h : x.minFac
  · exact h2d hmdvd
  · exact h3d hmdvd
  · exact absurd hmp (by decide)
  · exact h5d hmdvd
  · exact absurd hmp (by decide)
  · exact h7d hmdvd
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)

private theorem prime_of_no_small_439 (l : List ℕ)
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 1050 → q ∈ l)
    (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 1102500)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x)
    (hmed : ∀ q ∈ l, ¬ (q ∣ x)) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm1050 : x.minFac < 1050 := by nlinarith
  by_cases h11 : 11 ≤ x.minFac
  · exact hmed x.minFac (hl_compl _ hmp h11 hm1050) hmdvd
  · have h2l := hmp.two_le
    interval_cases h : x.minFac
    · exact h2d hmdvd
    · exact h3d hmdvd
    · exact absurd hmp (by decide)
    · exact h5d hmdvd
    · exact absurd hmp (by decide)
    · exact h7d hmdvd
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)

private theorem dvd_P_med_of_mem (q : ℕ) (hq : q ∈ medPrimes) : q ∣ P_med := by
  rw [P_med_eq]
  exact List.dvd_prod hq

private theorem prime_dvd_P_med_mem (q : ℕ) (hq : q.Prime) (hdvd : q ∣ P_med) : q ∈ medPrimes := by
  rw [P_med_eq] at hdvd
  have hgo : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → q ∣ l.prod → q ∈ l := by
    intro l hpr hdl
    induction l with
    | nil => simp at hdl; exact absurd hdl hq.ne_one
    | cons p tl ih =>
      simp only [List.prod_cons] at hdl
      rcases hq.dvd_mul.mp hdl with h1 | h2
      · have hp := hpr p (List.mem_cons_self ..)
        rcases hp.eq_one_or_self_of_dvd q h1 with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2)
  exact hgo medPrimes medPrimes_prime hdvd

private theorem fastAfter7Aux_eq (fuel gfuel P : ℕ) (l : List ℕ)
    (hgf : gfuel = 2 * fuel)
    (hl_pr : ∀ q ∈ l, q.Prime) (hl_sorted : l.Pairwise (· < ·))
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 1050 → q ∈ l)
    (hP1 : ∀ q ∈ l, q ∣ P) (hP2 : ∀ q, q.Prime → q ∣ P → q ∈ l)
    (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_lt : t4 < 2 ^ fuel) (ht4_hi : t4 < 1100000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7Aux fuel gfuel P l t4 r4 = r4 * t4.totient := by
  simp only [fastAfter7Aux]
  cases h41 : Nat.beq t4 1 with
  | true =>
    have ht4_1 : t4 = 1 := beq_true h41
    rw [ht4_1, Nat.totient_one, mul_one]
  | false =>
    have ht4_ne1 : t4 ≠ 1 := beq_false h41
    cases h4121 : Nat.ble 121 t4 with
    | false =>
      have ht4_lt121 : t4 < 121 := ble_false h4121
      have hp4' : t4.Prime := prime_of_no_small_7 t4 (by omega) ht4_lt121 hno2 hno3 hno5 hno7
      change r4 * (t4 - 1) = r4 * t4.totient
      rw [Nat.totient_prime hp4']
    | true =>
      have hrem_lt : P % t4 < 2 ^ fuel :=
        lt_trans (Nat.mod_lt P (by omega)) ht4_lt
      have hgcd_eq0 : gcdFuel gfuel t4 (Nat.mod P t4) = Nat.gcd t4 P := by
        rw [hgf]
        have h1 := gcdFuel_eq fuel t4 (P % t4) hrem_lt
        have h2 : Nat.gcd t4 (P % t4) = Nat.gcd t4 P := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact h1.trans h2
      generalize gcdFuel gfuel t4 (Nat.mod P t4) = g at hgcd_eq0 ⊢
      have hg_dvd_t4 : g ∣ t4 := hgcd_eq0 ▸ Nat.gcd_dvd_left t4 P
      have hg_dvd_P : g ∣ P := hgcd_eq0 ▸ Nat.gcd_dvd_right t4 P
      have hg_ne0 : g ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hg_dvd_t4))
      have hg_lt : g < 2 ^ fuel := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_t4) ht4_lt
      dsimp only
      cases hg1 : Nat.beq g 1 with
      | true =>
        have hg_1 : g = 1 := beq_true hg1
        have hno_med : ∀ q ∈ l, ¬ (q ∣ t4) := by
          intro q hq hqt4
          have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd hqt4 (hP1 q hq)
          rw [hg_1] at hqg
          exact (hl_pr q hq).not_dvd_one hqg
        have hp4' : t4.Prime := prime_of_no_small_439 l hl_compl t4 (by omega) (by omega) hno2 hno3 hno5 hno7 hno_med
        change r4 * (t4 - 1) = r4 * t4.totient
        rw [Nat.totient_prime hp4']
      | false =>
        have hg_ne1 : g ≠ 1 := beq_false hg1
        cases hg121 : Nat.ble 121 g with
        | false =>
          have hg_lt121 : g < 121 := ble_false hg121
          have hg_prime : g.Prime := prime_of_no_small_7 g (by omega) hg_lt121
            (fun h => hno2 (dvd_trans h hg_dvd_t4))
            (fun h => hno3 (dvd_trans h hg_dvd_t4))
            (fun h => hno5 (dvd_trans h hg_dvd_t4))
            (fun h => hno7 (dvd_trans h hg_dvd_t4))
          have hsp5 := stripDiv_spec g fuel t4 r4 hg_prime hg_dvd_t4 ht4_lt
          generalize stripDiv g fuel t4 r4 = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              rcases hg_prime.eq_one_or_self_of_dvd q hqg with h1 | rfl
              · exact absurd h1 (hl_pr q hq).ne_one
              · exact hnd5 ht4_ne0 hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']
        | true =>
          have hsub : ∀ q, q.Prime → q ∣ g → q ∈ l := fun q hq hqg =>
            hP2 q hq (dvd_trans hqg hg_dvd_P)
          have hsp5 := stripMedFuel_spec fuel l t4 r4 g ht4_lt ht4_ne0 hg_lt hg_ne0 hg_dvd_t4 hl_pr hl_sorted hsub
          generalize stripMedFuel fuel l t4 r4 g = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              exact hnd5 q (hl_pr q hq) hqg hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']

private theorem fastAfter7_eq (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_hi : t4 < 1100000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7 t4 r4 = r4 * t4.totient :=
  fastAfter7Aux_eq 21 42 P_med medPrimes rfl medPrimes_prime medPrimes_sorted prime_11_1050_mem
    dvd_P_med_of_mem prime_dvd_P_med_mem t4 r4 ht4_ne0 (by omega) ht4_hi hno2 hno3 hno5 hno7

private theorem fast7_eq (t3 r3 : ℕ) (ht3_ne0 : t3 ≠ 0) (ht3_hi : t3 < 1100000)
    (hno2 : ¬ 2 ∣ t3) (hno3 : ¬ 3 ∣ t3) (hno5 : ¬ 5 ∣ t3) :
    fast7 t3 r3 = r3 * t3.totient := by
  simp only [fast7]
  cases hm : Nat.beq (Nat.mod t3 7) 0 with
  | false =>
    exact fastAfter7_eq t3 r3 ht3_ne0 ht3_hi hno2 hno3 hno5 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 7 ∣ t3 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 7 21 t3 r3 (by decide) hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 7 21 t3 r3).1 ≤ t3 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 7 21 t3 r3).1 ≠ 0 := fun h => ht3_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fastAfter7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv))
      (fun h => hno5 (dvd_trans h hdv)) (hnd ht3_ne0), htot]

private theorem fast5_eq (t2 r2 : ℕ) (ht2_ne0 : t2 ≠ 0) (ht2_hi : t2 < 1100000)
    (hno2 : ¬ 2 ∣ t2) (hno3 : ¬ 3 ∣ t2) :
    fast5 t2 r2 = r2 * t2.totient := by
  simp only [fast5]
  cases hm : Nat.beq (Nat.mod t2 5) 0 with
  | false =>
    exact fast7_eq t2 r2 ht2_ne0 ht2_hi hno2 hno3 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 5 ∣ t2 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 5 21 t2 r2 Nat.prime_five hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 5 21 t2 r2).1 ≤ t2 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 5 21 t2 r2).1 ≠ 0 := fun h => ht2_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv)) (hnd ht2_ne0), htot]

private theorem fast3_eq (t1 r1 : ℕ) (ht1_ne0 : t1 ≠ 0) (ht1_hi : t1 < 1100000)
    (hno2 : ¬ 2 ∣ t1) :
    fast3 t1 r1 = r1 * t1.totient := by
  simp only [fast3]
  cases hm : Nat.beq (Nat.mod t1 3) 0 with
  | false =>
    exact fast5_eq t1 r1 ht1_ne0 ht1_hi hno2 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 3 ∣ t1 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 3 21 t1 r1 Nat.prime_three hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 3 21 t1 r1).1 ≤ t1 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 3 21 t1 r1).1 ≠ 0 := fun h => ht1_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast5_eq _ _ hne0 (by omega) (fun h => hno2 (dvd_trans h hdv)) (hnd ht1_ne0), htot]

private theorem fastTotient_eq (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 1100000) :
    fastTotient n = n.totient := by
  have hn0 : n ≠ 0 := by omega
  simp only [fastTotient]
  cases hm : Nat.beq (Nat.mod n 2) 0 with
  | false =>
    rw [fast3_eq n 1 hn0 hhi (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h)), one_mul]
  | true =>
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 2 21 n 1 Nat.prime_two hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 2 21 n 1).1 ≤ n := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 2 21 n 1).1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast3_eq _ _ hne0 (by omega) (hnd hn0), htot, one_mul]

private def pageJ (dst i : ℕ) : ℕ :=
  (((dst >>> (5376*(i/256))) % (2097152^256)) >>> (21*(i%256))) % 2097152

private theorem pageJ_spec (dst i : ℕ) : pageJ dst i = getJ dst i := by
  have dvd : (2097152 : ℕ)^(i%256) * 2097152 ∣ 2097152^256 := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  unfold pageJ getJ
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show 5376*(i/256) = 21*(256*(i/256)) by ring,
    pow_mul 2 21 (256*(i/256)),pow_mul 2 21 (i%256),show (2:ℕ)^21 = 2097152 by decide]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add]
  rw [show 256*(i/256)+i%256=i by omega]

private def edgeJ (dst ix t : ℕ) : Bool :=
  Nat.ble 2 t && Nat.ble t 1099999 &&
    Nat.beq (pageJ dst (ix % 65536)) (fastTotient t + 1)

private def checkJ (v dst : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => Nat.beq s 0
  | n+1, s, ix =>
    edgeJ dst ix (v + (s % 2097152 - 1)) &&
    checkJ v dst n (s / 2097152) (ix / 65536)

private theorem check_sound (v dst n s ix : ℕ) (h : checkJ v dst n s ix = true) :
    ∀ x, InJ s x → InJ dst (v+x).totient := by
  induction n generalizing s ix with
  | zero =>
    rw [checkJ] at h
    have h0 := beq_true h
    rintro x ⟨i,hi⟩
    simp [getJ,h0] at hi
  | succ n ih =>
    simp only [checkJ,edgeJ,Bool.and_eq_true] at h
    obtain ⟨⟨⟨lo,hi⟩,out⟩,rest⟩ := h
    rintro x ⟨i,he⟩
    cases i with
    | zero =>
      have hz : s % 2097152 = x+1 := by simpa [getJ] using he
      rw [hz,Nat.add_sub_cancel] at lo hi out
      refine ⟨ix % 65536,?_⟩
      rw [← fastTotient_eq _ (ble_true lo) (by have := ble_true hi; omega)]
      rw [← pageJ_spec]
      exact beq_true out
    | succ i =>
      apply ih _ _ rest
      refine ⟨i,?_⟩
      simpa only [getJ,Nat.div_div_eq_div_mul,pow_succ'] using he

private def traceJ : List ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], [], s, d => Nat.beq s d
  | v::vs, (n,t,ix)::r, s, d => checkJ v t n s ix && traceJ vs r t d
  | _, _, _, _ => false

private theorem trace_sound (ks : List ℕ) (r : List (ℕ × ℕ × ℕ)) (s d : ℕ)
    (h : traceJ ks r s d = true) :
    ∀ x, InJ s x → InJ d (ks.reverse.foldr (fun i y => (i + y).totient) x) := by
  induction ks generalizing s r with
  | nil =>
    cases r with
    | nil =>
      simp only [ traceJ] at h
      have he := beq_true h
      simp [he]
    | cons => simp [traceJ] at h
  | cons k ks ih =>
    cases r with
    | nil => simp [traceJ] at h
    | cons a r =>
      obtain ⟨n,t,ix⟩ := a
      simp only [traceJ,Bool.and_eq_true] at h
      intro x hx
      rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil]
      exact ih r t h.2 _ (check_sound _ _ _ _ _ h.1 x hx)

private theorem link_of_trace {s d : ℕ} {qs : List ℕ} (r : List (ℕ × ℕ × ℕ))
    (h : traceJ qs.reverse r s d = true) : Link qs s d := by
  have he := trace_sound _ _ _ _ h
  rw [List.reverse_reverse] at he
  exact he

private theorem append_link {xs ys : List ℕ} {s t u : ℕ}
    (h : Link xs t u) (k : Link ys s t) : Link (xs ++ ys) s u := by
  intro x hx
  rw [List.foldr_append]
  exact h _ (k _ hx)

private def d1440 : ℕ := 62089763836428778685583766077663247313439186688824918130537921333288945508585731134174291749246080226854128645305526863205392921346868376747327859692416402545628538271026424110512958758043057903027080873562403183327603875236391018814605231697072627243619134762364128343096402063078394634867583560726737472024817082615777612577911769836585231924609631130515513814618695765837615239246382781430965177227226965618329738485707285565180113434495328784139278888843642780314520159667940617569890420042362521490458850485793225073592835959523618214156308028239828569849428516193180035495474792330159073721894871452828349803554992744101830999426181637362941885417404001717913516435703353064944518267766376208751251505945056743294119473808828771337129189284784060745450439612689499258192467671107561095532818211543257009024563211270689619113345639758819509077178315256852532444578018062780338559512506716447371372198982670690582031090192448297901671544079712316370838661818254391429149602601431655594120171172649833326418202912352323438222445859520812688025730282452547071752109496058174852043965805745285121766147071800807732593250051455745567480746317282051622203440818439523869042684436598658938920310433707450271515139008436539076383910902564617300240980313336198843929851905848729368709118918886771646844011361363053808430513290935282393977644995749913357444899416455784242454220357092525976996318189679868266611689025447274535164267889728005734734263288760022123246475057977374831996704052684454583028730336318479632902704189390481233
private def d1441 : ℕ := 60970031293433626936605083293336402219185594163656262184299115345993471500428343349125384760756735603456866473104151960592543602001653712402699026072939020781497967397701700144046305227222931915704856036548056560197951732930714344645336337482936405124853547984176523092128289138934172801436251348732881529844794542559007249864671323575488117858634071799185962758211693851928060543290443427104878618106549866458717545141886300418503635083384764344324628844383045900040768491283662254668498838275578234637579398497100606980078302181598735885886942370139102240394811759288451278338311916139138664536994027596026692509000281266989589112810066240539958578769258952273355619145722263481772872750603493044157144468870837116030605839047958717758523276933132888595828300377065054350053554987077724348571813217976787926167840699372526257077018165301216672532393107808812465938542110922072189219531850257688152235501666159998967945649181950349719296431907160805194389318386194174447958644616765079477162894321779112087112238529751220774573066751251287437608065345231925660094784730751168599416542019367761376063654796692913479202937667475160602903793457678079466876222955272330323754510273205021167594632274696943030545100730101982893768957062964879679632632930237648344317788720930425220795220799337806956647076050118953706597229175203381663194997276481877925322312546642574914892925966714697593803521088064299710302358296370457026717301185999263892324940521104196348774606013026898190577364752076668530376286847138008552803586187586464229
private def d1442 : ℕ := 13426622267579312347349116404428778059277615661591216564937700536840856456139232113447060271046688266843078083428954148687091738107147878293907043954484889449842051831901259709026520071195395849090316169186656849430235886257671982635502322859338704198969986466895267543080215993194009026459179539461299812590968246838554791662322304582746641395601163825346178695246115410954416452939215874354550211064179334326682440675350718018854411230423529229563951309607955837113217386817355658973390480361402054567248609176185575483689426584930191729871148456764372533867137055825088231038205347773768108095052863989477027405887503610848256571527387539657485158290685226015609816282313699892364286970603028322563730507450738234522606466288304273306690992730889615539272390176339808020996672761895427665399828906964463795697249980480565385487339955583734926148743689194060293576171174625146059238629993889457521988143320412523840235897270398942023112925465095459129078109777181252732837736697646176839795821168080197250048284652190952411249480196745562843845016059177303514715067841920281239355921452935070324111717173109321430557655463494631357246381021363679181797533640669622427629181053260793380799919181659689900104201992487859122104518334343543005206599657888325136337319104184196394565281620697496799861111277127728989901909074600157268293812445187963817823535574083328331581362911696878957442274596301251985609595438318858963134236294515507046143032108951616230249205775246276661856772714059818940385566405284613348337511393148503612347167347564464255661244895498290252226785849
private def d1443 : ℕ := 1091346472765205365868486954118098988770152844362847203315180852856302222302828664866062843073428486536993080352533104842425390579940252627223331692255634581852715380220867188610204742790942593586518949076859616514126523224769180082394562354514436591310189076484919295888150906106034544880526126307265246557272269900648149564821612278416137989571817593983071721540300725930720319514687901754286002437076684230509350878682704973973222451807193665911772898080777718733142171934230871337078005549810688838899327492708521039815796011386883257905573811254383187306965791612690187598637407859835574739713575317293852908784732877322713864421283307739187329867713247908524118406350967597462176687709885413360305708785059741701671627300215379162269208899428718081459903958240216591638015548354775983562696238696034276773451330392743379726576295990288381402755625272804511651138051895973052428826672103148451406152549866640692021921957002324321455978819006542794398971941951152164807847254698325324139536012609136522206290539068709176765186377305486436940439956006148799402486882111667202255721605451883752873453797932246100251594540474213218436614004594319371719206959742390275451470073866709225355053147458576689625995661888226888569084924503108003885995962886994126388528316252299484050062493804037398485123754254386813770410388035688676925753900136875935057090838930413844655483437357477383595597618346500774020431253198377219204755088593785188530909703140181156615120181331267550431460037304845210453063817225992314221277044270908195228945336874312572390027021548808652517614735410029876803524826675866876568661946217
private def d1444 : ℕ := 32922724708545241880085686618018496402958659925447459610386011429088190295360755923863516736356099470492414717209759444381122654482592188608690369447675392205416061450506009409994155184274465628067801645104506067483135137599725636350454199570570212568747041582683546925112491891650109306356107861671635345361712287063110585289919693868763320294713220657725028630592046709733446847417810000368416008082343488536598029082401507907993054754448063796653971255299702223460969597415492755612839089295124788801827611301510136752811861409442717902578514049640976635091812804670118923932309377577850390788832675152324844280561198137262101408781279976006664146501860150894772714155172431948791318042206814266355242053587172088964230758491721430845611708338952957930938844159674741267798799892692897062359627257289445413791560630416878456397548844581978652566804183330833142535840309636211573124272476318984205437572514614525051192180987833461888403502363569802435140456822675442849443347591883979983320798457626047164771319013991549322878987147505364130451268935177407899660820187952509876016716242070085372914963429153242963903985890246921488985839986270258606805386607268172502241743269206460977261600712182908929747367272334301792282255394672157561384206522163086674033519559309769321306882081844748742871053045313484683020783171154218445345560941967391855747050560318696222334106756291109122884248059889036605762146649159372465666429848980312064227235364509652901154014189301422679409053700985549623905954680391214532899417587060813625193399266629016784363552801873729481215401305715418062545088236496377766986356985383135365961012324012033687764724780632664384053327852850105209486487665881909568500424321
private def d1445 : ℕ := 13691402121591887257556110599231615630077008003269846211611778052970722196362529194833059110602860409398969506059817402820578379323398090394861627360910885721669524041897661748493998415283871623287175178160758512862957327898724966461153482371620244465457619790083211591738891771571616252534185075483297085637025155956091204831014354154458635784640781290735471589321482165338708492329771528268280605772239973165392259063999962707248303129433661600944810623978069141704449783605414491768160492441508964617002005976216567996261415109957720692831640690966885897221347763741164552403635548709611877319161130596042416204138094118016318270766161135400997818826897904911878991010233089160046859397588476449183427115142567925608730809849185291023811261737939282624868494724991929128120228036608797212515525367877139664446220366549985521861607314773156098822247523302869592757752758726524203775653393824050285976362067751682197579287765822999602453310616294296125178800908962782788074764243757165154026668047782879571758606884412042400341901346878912305016569334442790573512634135185981611583067327284443695120483430804061737476163821243180882417509313006506988710531687173385159231786386434250533813093214300257233619504935263060337148807449277342532404632122364980574319285773065260157741778568243086841968332402108304204654017748446080912719291842203601064646769514373296102562169159515466027615504013067406776907444458900480280329676422157869836156509955070236306883317491706381320195730512599438942823758227397002796204455061404410710507508758597551760397725651143352051186886435719675808434696739092336401433603572664531693119654382777518211727111073879065664326778517873343911747138612663228466471514151226378595890130223456508281694202024937024993125857
private def d1446 : ℕ := 527809748834751186434376310582732106511456598736574811476939441160435761827487985153776919113351331626026784699172401147431102442800980730051048877142188203269532245169315413352887529254498678810220840555429870343297123218267352401117400320588217807682729963684948948847207809756547084397869844760082703197909209596695958418149206219081486503544323393727589233495078002532426184111790200421584764782104474704279935357129129171585108005397911460728566572048801972099820718854937468949173928208696073072832813358111293985515305497378440025705748376374303611973552500443393310143556413329542796262060685523314446694902056874401624799393639779912349255265559764361760710107530674110800632416232749839386033574209530999234445577182385035763919836726473779681158098857087505262792051336458021166693090971581435328199271749724106414592443718171108778937091179883322099902410965311789067343060627918181076271673031017240585681967845302119452850645822217320628502973149249256609932231993944116886848614357192397613857876538862454768540721739432186649736349652078087367631754990121589159253669496810419731720402994600362234630936295022368925768762489494710557636991335022647283805352803655648683052887686149944623027775940364291679582275485479929000374082011351028233926712418923193407514779628382034125779178736999671390384754895307253094108700043162467298507898901217345438865317618630679536501750873418037227944108910941092676315779629865738527059837595706049481288294438663358383040624724313958418926961154719099811061652395452661425721210341763853809251401483395545985884286626412357232985291958556017321835794799179951644596455684934505030349600235246628399330519615011863597073900046966658039465409724118698691094037444629785323148268132316480192833507720297328784668343082249013462065
private def d1447 : ℕ := 415488423601589016608600202516655485293602139514385099673946985045945836885243056865987639367140023451510024284772851356243197821447783143806180026639662766320769994235467108312912303153827331204583682432833823556186762309120773798967998502111146389994594840383935245588043259852775458471158634992950161531588996477282616046323527216519414281138989105622792281157037760268380492242763604875395120076632096009914384607300405259194191173230879572259306792116400494791364613503677899648340500481967309493129760796840327722353546606550878820953952187139461303402263497240788791901167224465338732022559172555589262828633229731208542346725046438522794421396663826373344005617509474035447352124064120107049493174239092212559459988377148724078429002537965333701163510524020621300084324398199184371730036751221904080500403921615928333448163635512248903372121240089983321735806414254534245551094106318011090071375994785570730194869721088099033266565537089889028398640830823253166579680340131768779715918405020256084185727453038244175384892059856260727710255414096852608512224632841090351191933489595712599991721478053341198724717729527878100732123100359666056630221070150771630400656221326879441616943026938245340622699215091498661718388871171383255671885057213433960148135365634461017161385229144780396191434451074634435367427165710895828654542326134511111508737036396497363369416358025814203409208547656764161456536838371469847392872884359450998501623250413634489064804448279840014190935302572954229028061476582699533315496421737830625726641624849671194409546986032369419957507653820655737545234726843779540943284313097737509258679556093488273621671079072308493672225017224289279923413608846607932971338514191033128910557131425139660727524432350466183416067447050422410210664877042251421320987285847932573671757338100688810066859539099511060201537
private def d1448 : ℕ := 71405443305798939778310169394183014032417274263604206856432082645685304090919068269610937627351754072040978918709578676499832104058103681924114370309103718418344631745919573919751598512264620229531677548397627442988097908542838440801844433457508367641879371223934897464204174169335000103390528926456329611315878602563760681240160698041781356837758925645304483670961194682383902265468989174587229087258150988877272218087439546977252793918020190431167199636372902314050344348244591084354935950997256548215294179500736155652960179497856643181264256318689196488545956836668413269921765311939699970188186777389937532661804606002160729343981073003068603662122907887338286475778497735374133705704563901583195083832200067424230435317308269106256952002913356738691160536411746874788220532074466659846077040476486273897886186188351706770322325214531742885604735788051230673994286517766193770404830355770225949243386435052149565394700644898821359762831270174487625178695559874711484950976693285699786397946473238625053764447680733405500363785189433201226727971284870355070506716649274460282227716621787014260693263164214979011408076768791494769938797170972228133533846708234430824252701005438423569765199476040145401780170023491240841610946072810055611283352074331032590928261084200427724243078648157968362814007078008735661179168791569164766270903321140002097540057264419668365876161031132075392458043929583137593565340703010812819133417692911619355715122472210237900995801396548267527450598241367049945932181404610491046702604146433057770737019124148329056536558999744720502912373376750328686397526577724815361274490116017516872071088714617757930059798827437564047538643111889981171029919868482263712393234291344829737549700035438761295596186531740803110328355109033945228228047034439214627102824255256101659981688761028924697397553934670997931165481634328976774571749841760518293123833360945908277643771046578280955083345393649716160423503266344753
private def d1449 : ℕ := 20295566876419391486891432640675742434501747818181770562083018301050099393193202722559231672367406383911400408755843929284408642487422506872513014578437251695408601304637902178193314832001262574289754917416721753489248424768798994371621251352525029569044782012301106657957583808887297033691901651481329073222620792231362636176817571622308796799421970756105289886481511579910826992601268590773834350027084421585845552952096341628181433441774419383564402905637487606771637836023451814848950188794919563907489578808488304688535582172941704220266205548788246210479931516676067496592858239855039882902189049409412847809261381979873613501354300005410618944342105871486001196306847976169820516891734998791201656870858941366997666722534179435126194658922391031938492155377982508539155818933447134030845677714423973600937117094132772240637850740612128097391855984702257016584229132321456611250424587687751396011811235710929591851421160085612169889157475336170195014011200035260047810356328339948121697004915412594237798416296970520022442272526384430295137604004039014078372716778536842299281925163084895256541366778191152611426562373162498985250779416185516278732415608651123617212378347754575646064180239706753316125911026107411269797328517669298748305661878592755951885728737279247767574502223665107572712953698437633312056714417395154002323969542111523348655992850719145272751076142355508497817231163271690421342798923616939761026284303727813823305907909335177497303166609864669076454137310403378679618351797467006740911648365821637382389033377041599469915049807679999562467573830944241776182403738007545919148198366354420198413812947978548188276560706142017152120080488390981297140410641480427593636641543648524608909051352696853842833246590144373624173856187499003540473629380685923133572080465219611047126952261166664500433313116981900710058109688337381776468421363536528845583644197249096947229366546937092754575206008834592722843426638803319174065467902336252491910541462106802977952348755832669847289682686640770410688200237732098354922614153047041
private def d1450 : ℕ := 617563660396130757949309947464287277270448342358322130485909378058425148589687144234700330073322344714522466765890885038535520975376194690709897488801797430854545923203409962603738649023361389635349109493453742907055330904950712233390847718847104093574932898285417244838352880955811721923562456814919972523592299843417433728644527026980876933861405476759887529905415712731596881795850617714653934559979485637428882601995205462411275035443358979207379436473129802999802123805949642455887289996352323301649546378167955558684725132578557992536659077329941238798749103881674838927658023222923153138892305860485258069054296413479302368776908775474906139384307503125181352953309586654324890205085880360920751028358679092915301367730997199100701071505078585411472789035251897498205711366932767613676349211510499042666698657188056687260067228755197286480196164928025170086893201687277383160635719441252681426014488971209088291000707644807530754603477175694445363767708706085148387184945424164343948853099436898282649587264656398351695758632482558542113391977957038311818435806997166258972572063054631488146481474244415613794493377021092120761230582813291127773280496913837522769543235213108426599696275327174072595406789805119447721612844873260881956678605270169426265035532730313654059204824688652018658923105637288318817093134564963110012504690498315865702112995481954990698538681890845974824681405448241121694458436800141208438199707057197485360421025103456581216960917377564689206686146897686252402628285974200528624539784021419186770707425643751873739084564259382644526999785727974653660820216671885684333398454485356170398181327522089686577298959317958712982821781238510642624387195988646580945365563392701307033607379253314857485876268413594450304350999363158520383408994598143256975765924100452490811169491774055112438396585770162238783416607611808686114698103459977202051479155127626108146888410553958657706126967913322541068416716884700839115744869941752215343041253302331908647818428792093129019679752295313120506828359604407589292742784717202735461701702896183773703375148024239588576989388602067294956799112405750548651011825759297
private def d1451 : ℕ := 40018836470570751097137791465477101297827186144753323042900597933179635472144650656300610490048985589292360871154265508713689404555888057982175991828151446005529542650988750112079731553235733732765291777605385756193822061597246678463813832400090056382996684552512572336041211103536181934072775443299040871334948861832339231719909634013831229635544047918379039883538531711598140063865533871307565695312090473276804485881260449821826207806737485156524880693124169728104291341088074158876582091045807967488597976610429859477476947642957488623908223645126055774452011528629998305573798500403285482694757365763301094938007913404500464992219886708054635349703391242660483373779543884763294446651435864441336491699584839468498122980415720330036572751781554984756763096718735008300129269093426783083180902503968556206926601300945615421569537910331739477430550324147956126226062845721907745055515250505989729628558699955558509602609021477508126194834097785422266049213780321279337370301420061576923681519478569107338270054247033752968300727410680050843188182571581303604273658826596593669378091527939975680009289079944148586734699395938992702207794063784910071790876366409524337236226498077862589719219567227670587583578192849450790679370922956364454885007657639078077122446609731067330818463881290816348667424462109827477116559173550702237086309198884385634994026212988654378386620188220301827092605014328233983669388877181809293958651013262769954885944199648566150942550464027946415467478065442994763798323409805566223562654193750263817922698627184227935960460950214503064047497603349189040662212099848997907801746330659111006760321802896689631267513275673791024427766101641760529752470875291357538513769858850896228692690772399519739569052168063050425235515862562072970440343137551813549005456361647802134427163646455101690890457097564571965491377249061007372819151126005919824267256155116678898977802453267883573639767737766961842441794471227832936255388097817224084476966571071104759503626571224828248236864255067872657719942441569880331092575620698658994222984147483973865683587440673762349887502441887756870240355818551133019231961106973855262682768940571379908989668772279402939169730725038835418182842535190178372897969583062812273
private def d1452 : ℕ := 5433832173182924536798938114277847014924613648092724143114193700146556406451345435331344332693092962165817956524278200250050270418026892621246156884605408010208238422879081927097922455613398585019530396460263707786283560879787106103878597761020286251809529273811740302463574040657334438414803051950605239753599389554141857380767570017847963258699364740779874398655985652467895495071702045040702420126746535904825971633917546154182125874630665519480543259325698304043339662361030974644770377327445895442222339333700028561349597429059622251309138515582648959864250216782502434902115616008287634044952025551647108737845245853666050696117393341978812621167006906416254114252924483932735042075866007973118041603798402262263086238779104711052419290491568312662321986420925872391852128491149596109188798882944605170927901336075475991254356829146028214742604048539186184437160352489113655112979640735832307595486063438081897433468995108691989875290072653027455238721043834865957976705740346009516380710126716668096059207249015432705451036165363000439035880164589777092115103373104900836444426521825231832817368904905946643693356054431774298286641483189192918797603875276847140613986770444166508325220476018706210349555819505073202335089283680697107621300714741806914928832922632658110303709930608841099928063337860603505574981065151414623539940979023423757769176361586832973429020508575322231932595504942497007078987025946396939080528988347413656784906780094600003420109035327761030547394740479930607962245495200206808441032100974458935607543005074126499026070828610170316886254917255969211213391784470935594167112841752061479784479507876387831858989653749089207347823519779294352377448949102874417891206420614103803229566562086099648612453395726394912610909384847053963263239744198294626409329381296205900178725534164608504222707581563322605204011372998750355054152913747987211137797699096368591422276056202739583945501990659062592742242002331555384890353770678849495029111989852735528393141962637186314357130837973583570042663818522670823660763874590653883228697972653858818071028032704573759533345678293598466039843082940921450266413343797806482672146819017887314865790043887683710603105681802056269341169724215457667353663474569727328793777144724416119749774250794001104059118765784601409319682927625676305965056523002051764783333539041
private def d1453 : ℕ := 7911333548183902820387350912752530544047201442644925294350473853418351625832192902366453908885977490815962892013999761878301486035083647135844753487385109559434377319660133085884917108295779425541999004298368590696741563718379546400492537781054385026798948967155017117244306605752367530930894841753108421172749230018814093297300775514740759876108441044741923135757527384671222504278056105163772457303932472516578124907937780877679840298093069104829537724266538640818888427079771807980762390813235931019187900085786418946414549245209625343153663139000352989717585029849470385856249450871864436590144854794916233637983365118141531749884092662062503316653178527909440039417515140765119298796590833629111728773061317163265177836833249931008919598209351302718637143491003433969458208793437312671290134798804809701754687295874158682659647995282131577421928830491703866287765485044592319918609605056300353570092409179494955445712687648989673577229659734087950030602567472211909941272232468974472687215051332517477851622361428608157075110758047989880183882898233469617057328165330769478600871233764753647404187904810098957642767760326276788625528300050322175880512001515119845605357626897563776593410553432252872457369276768989932056196000138132427107870484759718061421501433069297207198969850877095610738931926263668167077728752366153827795100810129028134039322300288345639221820312442438417459374707421235321674799687566429302476237746293994253982157469490128250977676932622562570001235290951539963076964329991428481612563912591674993654999428701085388309470085615410459453038332888274568277592760879455785408353762749897308654811099431546055137371321954003017352301280151196760510063980820963259412082533937851438519401423847786344237563642351471933862800955969493764827057273898366131730032965944384997094454288155861441079365539876404523254579277839803961290479219843274800879736792646885767240659821700797689526546566872591908124478899799138619577955806469338526992456157840690636182011681318418330940931429999746873121827345637964508737438077589445254696098812250822795016771403827404586531259934157827216699064264943306123577902043054907999264388369186947594526793025168182169606433016072569008804109420171512830441083708746999624105001634927760977542543421671909177221517846354705186651534977943027224469606756548892920186177065659248639463346656718629296844244901390529417118578475705807132403861573506228486751868536933019827793962021026441621176273
private def d1454 : ℕ := 100427117119093156175196753502125157146989277275890680583523339496946751652132651064807299121609566736610246051969619793488950524983551328151455238527539015306343058777467080682297904737103223457762401879716741980660805742386868853554874180244686827443091230247148260876945319788298558154075603251587120831093368990664542282177996954061132988358304727279036380585648720081991059446965472662714127660395463260863361719335323173392126032354324608168724778873683184978066874599325011163601472080214848602619425576608376669724687118551079458178964010083334421415159243439025086578539432427815787421693130760319965914858449458571023339061872395234126638748284413592821894139074313103350947421820266198026563918285663618685811801477810780697144083153037764893158976010585739801909143763431212761396820775632819566195316562441861282782389959311486302503210609280141727056505091358225830130732589070243488828898734563638763073415402769268847003423336310416638852044761759822245949881557244987093844804797041738107241866861483521530131158420693537233261976859312031898869641753883885895590089827140257595045249147095435239800980548031522178836517850591524773314614588507788417956633083484696375537994032450029748942925032111939349331129998564907351705123498351711610098190460249585969787555716615940661797357530570244320624830374572280947311194755895137130964022797515232965574472829594274270979689100272759618113134485488713422162297342032191847051749836088160277116044642942935745135814053816174308540831592788755500252010914704690736138023275208184691239549143266453349889884293397111599719886713780299179305296896785717698931327549956220570750126413859911970593124498562079787159708660792609330814135866838343912756818199309642811270841376558246009728843589499436862546663160790674765150922456085284528119625745409801040682367181715977404474949017697401297102208569401855565070008196535580341165205904404333153345876466284443052510577761998974165008870359371495408331672356520073154319383493951679982386598137349041186079896042274793616564854206078404504873770101424907292304142933873710636017655202845173627867384541810600171404128965219091808325270585133522285391288112378667628421192701661130657891281782507562257335364388573582863971368493449528847081031411564559375551178830655454037343853929110374163389594422208525576016411211181930119731897585785755440623670837816949172062732099162527884264258630898139143566431299235386096817958337950405322963288788601523044066986288378923784493829550409195685096047289652148935168441967251441175602729245206662958177509383228229743213543043389596917469
private def d1455 : ℕ := 265537888468642567343774692383561063651864146283508031193651907978329783089052444763139173635311453987058880602597318568503082217838640179551043952683161789810838246007941187638803795747968377896088784240327703579679986139679063755593635829669136064593767055074249483803254790324120836216877591058700696400969321788946439820113205208677987723656221680708764930167357722390158441447812621219811366820705324767126752908385587604011242131587193653103272057064260502711448834364771188952819868986753028512558549236361783864453797495753423441458933125276357355294601573298426940239185751047841757206310263087103014448896184078593842454429238775547312697465944435654779710828394856807732542380041518660074580359056989223156246060343491495201014527057848646190559479649139251011242010303754392276386012013261350871426127512896614062388150957463282997504863332101359096981302638207592534778598157082171819718292044706300342136121965192329344418107758012747601406338172082092266452217159970798803486508737600081962599796950203550166941701824316079953788346762153842443494891318844628080464499068186392974433945515821089614222382742267063944184016844814561866720642354699637106106998127124027155348733153991689759449995464309689664225586498073264023883458099943372928771494876062231232357433768887603873321697452189203080333080472835871562276444279380186303269753629393491671940979300264366503787831193653807679054804955604822493095323392844494206787629552007742540719818164440176068839042235008547717901518259627540670885002985446201198346053979124545583294393630791401782860387747026449884921347303467909038944362416775149618516105019099040849455589149141406738524601676787189263251135725165015992293314540454451146784566949657438175527798592076303285259259641823001561802392282359872959670938617878731151631531994414552326087201840872042549372919608040360888072503762365434305463868294912657337634651463335372019013988204022829279139226935923568628235922428616370146251464869680666628439596072671510068446213651170626858896931115392692073590788165296616722916029530191370636991064301301398089381595566917329435302184369373331390232673108068411317349733944764029756376288335223500112089823032089917954133452150797299332740434581055264219428255516280792099852863957280446284313943454003969285043032851422096465978203336510974893051540991389768086674441221906994304193041635981469781434824576894857507975940533519255571706740156521755556005989945631981401807352626599943499982877806474457550670108551309698769374223973283958225168192022181036423265644131603579097107090664305489461268724264833387961282889834160172230357954160589872989332452625761027447022535888211702684166842451990617707668403356424099101499494076865302257841
private def d1456 : ℕ := 714594588762125058721017982090000775867841341987459052518452166696486112592645753636977152137577134382442478970465856667014841118346893074130939241660615919111903917177123519537930202569731259520634542160996140050486906060127528026162785631131911551726132318205261494031667661420508841875991780011619658751794441279832452743563790407166072613715897216710727233437077229360853836441990430105754188138714653052136535267750199418597498429378834598307217580197898804492121548001891655800692857052949895918858671031831001903905806665772454391948682121222719536190633422551692258520381496380959880611754496040059520288209244597489606678714687462197488775706128733523479355185408014692819833815386882736241157366572957162437460234969533497008199265299545950876289070169034638605140936570434614598664714195061857187911540601834338931608264525118242593976689142387966081242784065124467487179023144686107056537067842917372867143154314021351234701793769081909763605198217219010669600885673931489229492606451209386265991587473769995055759216456259345518284637549307037815653537644331642247252198716521805566166352418923109179826601994149084540955102510970825213020213831576447609590360844752575442029770912714779487954993407563063009895632118928142576570458925203419072033703064677981709877241869966808343951514505911546982691336845870523207308483133326184157726719708586909151049975191514430913421972269462082311974150196230636254636817236629541881129143751457574911598870146984151798628789383692870087113159309674778668353787611555633216260127935357688916309315024621384460083184179364223738509212723220799718912141487149340108684175623645697534009013029744937081973149377709735334970035445117276104113529229130229024821508097452107457833410253657865049510704477317977219052183599532186505668575026136203880217470298012714977832300146014391230586051985794093163953168935879674747083221825337594463751681486319803953672774027406478053737497294672380500002313838358846290202664345850860053480023241413482605569788294321809003198108346569417112569439000197388431017306330049528517889633956148765944116484421743029249123068457118308315261948597833131683702367580130386815352467738626914174128480478047809652166732999810904467231519429633562860221899577517476307503099562073439603616857346341927130016930231001788954281227361836190147747061123550329396904003557705296894976359677646313534577722872398223047673090164036965981456547071673968586912797581532861991390700545813914266012125783079323727975623963597511684210244439355092392420075623601856054329678652559474044081517795043412125985637545219201111722029272600043070190216861337037103086941245562155403817742540634373881233438691989865348502337107482958425290190886870925196157260154432024399372959204015072288265591355075804305006590490882765971704087995340184452653779689215894746628033468069411054913
private def d1457 : ℕ := 713570494130899830727135533957367834485224274979288534943017490939149473375351366074765781823800525102314597243201837235356371479633473528853679617736030283365377872100925694070181690358372109650080349823874634715467211009386809127610476115361812266029885139558161636099470576388414872088263494467964425834868836480828025878202327548104495174449412132108981383353695819917314592734953150867862093894636223642736093380203037770190086972366278875507384728859593326226194195304773141885689411876169075194657889952992346821035432965573812553652754267365797382971059175459351388196756860280978838112071655677281849581484060978039407139634651948323244992871370099475442035323315411174076465938023153827840453101352026023790770086832076968451338597352601628552728801536435810851333663185528351053905536974321604434147049472700713286678048552776762903567875666117499648111187999763135927614343250442039163984603778116909515695462383569513835534257120673283188689719802006775995330246402601860220628014623457876100605757322584030176103910197154470645724211235263799089038003920642564839714903324765663883151593383960170569312239811721421979241659035387596976891691022647468238134280900521968425787794273241677368671558110623909557242019045981617995296004575464436772972235260151183277913020274853630099982432909501562574565115471515231536177763318338718417354240456807563781571773071456402167560129266529482488477984341710291766830525994660145365903924075138752312910846256973865312101041369337619554508513851307546743390159157947396898114246047909509394242511154256656645719273266312087015991910759885761541991668777560007369296366096505852809322380565337470494597364085550018647303430376718265189181163343146661515362288473095162582944480548478933369732373646579949956419099923242128615889185220748832457465884392259869793505546337684033709732513423833235285140398572263657699655147871658122650626847263395494556959124396826130929167526305698913789238593885522101672181423275022912336929048070535043459506327586534299422677788862579152685370759686827576988101035984375759343002364613519955420417243834889521737484943672419293906838223464068257175076301006586488683096564849707653366946014435397515600134723167067660488906941659868778666514058908031859461688691402880726738038184959092360811137775066989645464185945350103776590412792404240983521770493212915621385271494760702352562643623030271528193440984191014943043680352058499938701478902784701607215046515243014401075183111042200661290162213474408187642782233888008431058341568208482593627215754253008672329611167351131785454553089699785451219325281091667472073865011441320437011523985713647921038900216045686250623217159362138493327024426846680527340327089169471192528230914990691255070265926423260996546484177214688440074755601966056022178440678519398789917678559886875370237707544249144894205766013732825750391418394048128062341902152862809042575087386774321745543791288135695056095995938206404335593630261336945220527255181118443597773315630846547212426870910655030914121
private def d1458 : ℕ := 17155492012582116084397119935747113326355722312733538076331466807207502784790256584755475790612628024372438296911676476917530227841914753183678198589931011972486985302556163575990345136367414670065680220840170364605492947203445319038507395189719737530481337851737994997243800088805051523924806131958973097477603804901528615078331982104862618264448972412010513752581518113326512733999072412271570381354473104925865173917029397252384125236058409290414482137935494510620346579285935620491952002540898659178316982923461388391391473328447654972332990387429662280297232201993488472096102299024923729477476554403124052372325783722486373466687211333603709889326320044184613546884862338327000101845046142008568299225012958425613515651878145590852234681896505546887025189457367231321111941964788847539369520928826388161550458051680182878621499148034749090160237098945872917210128235214790960928734048308975737600949198843958634037910770189647421758364659126016311601657004641171954778296158486103778378097886796726086349249543176598487014936034765953518581566608894409701910741878221861623023090206766322251387686992125803972181383753315402803710045348855344711417359250160858251876413432318461504653338937951396002947611322875154041714998269611040271853361427096019107305502298667743810307716723657635070939847979354355387710376169395968869860584210258442741867291877231566962496910485360136986088232510578350450778244563471004702547046070421435271086226991103163557545019054066802738933541869123562930683904511802235393011508394335901247259295236410307547522205037228478062437477692646313752519009580985886403124643127211141325762887749208397720225797074795942904234384495479752312878162818810261476751162140261508449876585051368728813363919670464979575736319961680585447690236529290706935909767387605160041736281092189791618087524571411147068148565685553443894498923516243072453554089989078879549220393383101964440521793929801373999990198055233066696250551344759706448271088869770567615730324037516933530292024951272962692186350941802294395263913970253241650380654497339695787708922163718703521433155236577128655591956704033010400177691488733606610609177226599242978966445059062209991830310408810981069786629905124379875461524396255366276597834482936925339346228787063231512905532170547802791860463454510801497445121456671122271317103650615721079769266647161647233111601384636648998574089368762151579382084180178298964445005877663203956636172469076442690687865195220313129022314102895582198834844266132583122562406995632691606933147780158847102129432362103682335115310195343026819675534518107985424570198250173037716153498332218175203954147340984686471534112370328065547626191360435896253322306841042849834933148189926908641127964564765948037093865890212684844712577636672401878424124636001386595031682556262497394508168464381089129271835031000419088564004805306613069589974207660959806623861743098868549461838425516365163607773032512228493453109433806596983137339895584605368986655020718018546026125200406129969728121894338311968725343122382759560383013759182389437131940528325777994233684188601669350653908605386708074090784187248570532291913759943850812110496819056759905
private def d1459 : ℕ := 45660186715760391881229825603350176354620888515903768321275303687613187853618219568276415315914273438555075576785067879254785549716753381792621626410485607879368038907683438273014273672600916123549217921574419725779512255186089218513145764233658347057229796200111926477314690268370635758285722616949484360526227312585391099413187465569322787985618842777547568226457783222818467514538104545726750298536641914043711489481686113364184000735224607213890670361489029460304667023156546012004274184305904769499266746576092091370082173937185731875400074922273056013544803074462601037166857658276300432583558789581729458430127681795555544052055945334857615476015891691564216706583152729676457733294166497881468213573848275496566833732696989928850358932340496934190506735802595893104426741465018195202486633924679175677689925373431111440595665941130080412788802289328437312157608401805009525313409730451871794462889670223615483306922899198467736536398902074609283643208596652051260869189441836430028493199411483838485847863176974382146744163757488825479683853000233733496948661747388673280507119062518205927346780161919406281624724082902816715604063651397612765563214104749702375960905812501841102641201943381094571442556310099682721189821713742536949528774275712265192073385089356960926894118205958312935755963512117359778149361517040905787593112442408208573674893969239100469222649496340001242573050866721372945685281647421077448112317056777377507891532063464788889478628155887129415902567965497787879817695281865405458197239642015506699819694833239141064202794600604720272892911955424285193470851374291915277725162044844619735717970542726258313717555947945877490362459536108307114024528131445409200658288838722926881657163135072272109160277353630076895082244783215718478862321469218149197849715931028519792243784865780715994838217379042576341544073324330978216530099268605651956268761569120072865667237192402224317388173690225455022057257098355467523151581681489294453756241827731775718435403527861282263717174321683567441313158709438565923146898381580343372136821287692445476258413815007252473753564900617098257817870126082033119229136744734647829355163015329246041420662006019282669037615525373784985193917404885830297475681988978812322194153914626717090168100990656894480561538383374190596766255800027143459362984926503932199796943029164455105544066169911777514911172429307942505814086471452886275164223223435933761726814365347631184629403676002845097414141091998405619079905007320842743421168596658099487323433180389501958360040366249682030048434589031107521410411561665500607795277914322824110078369409612736056999052842832054011244018952264944217371643150179603217811796214598502806869632615327459908974973293841232965060534121003213126183166135478779382884913185617663555332705167345528159888211709241601753101847472213812076658527732715089500225410086363959803441101220302983871080004475163129460516358699207319053122212711431248033051922940264388280042333363917392865458111966008671888646564285358857824243662603396984323406769538646333138682884854226901164680084107444946982635970804565998748230196499871379512792491856864455380165880422614487550886815319421207932433576584685768487131968546515444948804587368410052870566985850538815410326838937907967267717198300348988846186528773211447057
private def d1460 : ℕ := 485437462448145591869886756057841005059414273942854153766165700283823606148546399027106349933444791218706501092044383470680245792164897568888296755120730584266673889362850296983981582928596324720521920366029231320618198298607853943278779364910750362915323269162028380819023891942549795585054275206667398432845201279912088453692072157733103223047884825368298181228515089140421377342483584907799853155123058389390340769496453688381562383489032184471287751808144547061766570298692321852984458435729033174984126285642869076729013020851519127370513573920401835419964865830712589921323823618918331524900868893400283530099814968717987017516398985211637255755079582781662090850970799451205273704176908348717453767417734760358318543679596327726977422102892410777529452909232737380210118706622184600671076038050367062364007490779820410562664829386450279886348684536820437641062866058699945934898489299253221090341279612291310575536258586839000748169172546229864445839465257885124415923659378203774321165672643408738183708966008869792107570808511693690650594655997668462356548334211207102112024244066004888980743926798418340982768778780464454424994536511876260698998481939496668418612471847504439160615174731930618334053752995644070735290040792845863005690741012085733074953675986956308290374672974720820227302338894905424047823250648699218769245078912157925755368569246605708743378122070537282795637073685601642818748427080086340725801339283998740761834241630730540535184081363916864292113388147484261242321386293482516639515756894914117451183965730363857990056562299681008602251836931051700110290259408946233043669058896606904609771993756629195547543625897502731177429660449169164400324283733043572747454584026217999445830753993051038427220122802136556557544681618571019822159900863868821495338691472335000581136063570388059821478564400718804882137304195304112783957877291767538961306321495747019575697224297382391975173579228417272866840529972988760970970465961866746718607469385722807449653762149745161856855459480993626670443517338143509028382284654490465676673708700893552701912819493515658242015025311910014442294829788312715467291851421311219612348060406001115948112681846289573536781971007636974596619242594408746398924529436235296662994574452420658699759299015551755764244728340727288142511880367926859864326238761159843234896600331601298877761150220854909665434408051838423791624019053964528373706025211341480141312925324350545828967518361599208742020773687410536157024268362664973014744197578503557396741836958027426086008052631211969602780529638124525403943930112830098979788870184594871928441618131550257113257301286178997093748037456315256435609497285431050914289832873216851446941386147934716724051140858933917319792256746310942852124975351154970644492274351009073538500981439412185208314729658564169815228261111549941726087490865025776481473019671253073154190460800349022753356128348704122404006094516709097448528933048620477780842842050331648954111610967190253511541815860356062818386215520433763284291427004744019481725011545777922671010842642335669996336859199985653907734623897986050768307046598846568772475372669563934400019494313457475734130763877862727487321150295988258540589631416813615987535769677542370086700217347518835646622429119411746744577612959930676133892963229384034332162816829024924861817476089549075614913877997083808467474985767787646957773015646163087955328467208694806438362322108314566829454328018947808271859691559548628249360760348838984446538691276467889
private def d1461 : ℕ := 608243530961258241169555058665599126275541072614457896157021433259973333132392126617071696547723693619875113564719740915993164102904304699464121399727405394373859060791440253675363693737307646001376016230596474773197198759643026325010984272442466906131323467440175615819965162146574130677168653850668750291797815094300428453751374366042835441474496687765303727244080991776998032258106545093596326250275488749533240073538065294323617626374129438108889877064723870990530754678977419173781911121975890299817980613833185276464819126090531445060508182182226831346473960013074446178034663570353680373723952133670571270275490191887013760762998969186862637273662780158361955610927862531068613509573718517452392354407214179428470556133120320434803359084007347388444412405172745936996380565929863258467633003200816816657676352106965506369105590759589732583119716617995113807776682769729521151352671415936235155436611318479416869309449869166604637960364334249331469012610395818373069218787222942350962860454074268434326835273216289019317484374072733426437485567633515345311907505707057853383412060332503786346295309484213364135740863035549329751542406830137936943301988478994282942692468740175015501998155304580769872972656057676514872477391901689963997072396838262358196647865819770101680357123925766985144948686480082667528608160957984438263990586019676668847195484393851991485160915557204785239895881334884145426805779488478925114309896722915807366778608926983077554772249790828371706202426738894031365111085924318368278288199480048633174691545193415223621871776653331421092553594638676569672515466114391226508702520747525148403957409381538139619396630860650524003038050239259568494313125259229421692213162165892435710370065082373221492931698956859753402847644330464333737367807531109195107371817701710024730511423894756828923356319679431620076290873517858869484821636053346101257362152382381399963448289880198228415900815810669813754860009521304019423186178954442903178176554020852765809281892081199089443983573330386434896690810991560274192649479685111850185204143739582264141858541684906973284469262012115146887973886738118341191054172602927561655445604532637198892231553290725419250412206284751497600128061123529129479962196048512658824321069056831200311169784040107654051608585453023733750410029805633079692947684573115342296506184317219496313156862401930262982038985396633719719754512671643010028668580374582654839654818399140025208831164725592216723963928444749104690464911431417717958890662430112140706981925383008499848744247729340070651299814114966492224132097341613239071297907763680092858605497672207122116404367713633955346502786926014905156088338452938038199394549350839527291648959483366360037219077688151543345389852913626564024744760401634236464690593762421174385359600667285364983739791628526193189827015958687798140575133700967139677941851061399595544174284592486521791381325264192461349824706665066321333559058317987798754967786369384229484704353400374099581577447665724531869456878865582992059104787485016214098596497182880049698548102819188632250550921230035470046734595274556366272326509558160061470654969242444128865293513651308301360014256214472184628651724675432184924610464981718549381399807707182207373380523351250450820889615704482076243320544464173455697548732130550348511516849436489971780029284543566922821479215943239247353830867567162684261770895735272187536151372710622319163110881773349307578915240901536942017200424519138124205791172359557501744426701725857551498531828532449557427698773224281460846957816628191962812363084996668253561368565822400757495973316835632882962470559169
private def d1462 : ℕ := 3500867839755420352684854120387157130422601149917621018235011856032652339644037945809836630817182084103031064044434826609823701506995330331827222929379866433237289918248658235063243133027847529769974888810817925360974067463871566543496093953312054807009503789781640142807008470899556705545404104143606419200304668605365674459395855741630221715014624656143046420180189279903759486829941320550951358359094611251088860938799397877695294434264259012722570473573134334989540455828604897715842560681957027807286423402140724763916220305790098531391093629657468440336996171361008597578672256467724259089521570634479675766163413791296529979494811322182491398441917413557978637226782317428299075271351882476740580582979937191601050191765516239121709598603627901144537917260995880291878133049036898250804260224118124777560137312988205543860483837637559990393633794991715516511627553078864258165206855410736772583944595488490212321137903557511783438954092496509088172017162143563162806319806725463118922922696206625642468355219773797489197649298818864912253020574766641143589158310292187576986797818834905391681437287808710752681149439628001528032206184662822450065181183259756576041596125073605702727089570334490817500821194013019085552092306451892740483006782139466505822011140323245425081824979714632320639122256850130873732676176534624293900297538453838471865727311489765708155164215586807630974757743615336479426356180299575599897302949196479595126440979086215963311957146895670166969952822761062962038774268166745124688408346041275341473387257074654735386493534836273754332706366603411798431930362010214402887930376064646088613990192426425452883963651642167191965236079949177751870953303193728832532085525987127486154187926214532845322443244411837323427959139195982799190854873638194154103271510159420261507862052313963476046846713120504031410020584735701419319788088873969045280851728378373923900161442109005707013658804882457582333631636605249394684933661968374932553561981534939808741570990853392105440412633889383540973490592034620843553120660072486630994572450665914221378116871274879454926626526338634793282502729614075169338162949363552848894769853836292978454898481281564062115849066804735555685721200887188388798829911838806859351475680958819455642219951785765189436948717645802025315384785850066394492085828921017200536518240404854766222947360925685712997756917430044035733225739149123128118220605017996983917354529476243672490379980812101051115775774127496346654105028240400047001779780674564963466836782095312386664886159993506491027979841414988499992521840740482066357476879321877700217069794718659536047711054378218587105239492999279752646234590495768954598134180240725564654829980696334551824503883907164489930779496855217098405089924376096695993001655763398488025563109765022626740969346730374165948989246782164482823315647901121015978694209183513356075829124385024583056021514494630315550946754207696023369208914579240593705376269006850951987842330676327067219225482690798572977532657371798937553188050347516432112241135031668847232708420685520252518937700286689650874200506611704156960473970902883883079023117690597497968642670180443210566705882526029183734643111214169216154596333019875337304339114884277760312283584877503904659131462286345425576009246734781741171496558133956543052269367618929056531695992273012367084593182990268048571912931780615197928151089346671573235832220822290739033640749617898095051879516660711064900193255824697768823994929959251746175545000069075666292310620104320900589151583830366142697777440481935397971977335280552739133207363756050743237644703633773038820112472296886612294758245036833128854139965075515646817561037892414475707700785180411690779923101811995259184744204472953963610349155462968865
private def d1463 : ℕ := 95313278202537909470435821465148749950378199755580386633051484835389920215442493654769648295423459176910445206051233552659842397538887491705754563455038436243669559377396471109938071988923570572562137583122098174746203135858738248572652523518434385462801081926267478038169786434088613385504306026926836259438464814138571216783424748830403308715918185817776084634315644449160582220380164578889229150007656638035668736625421315231797709626415794652643458089443461207204870426305524642151662379422804470608019740564271402613537007634054131911436123957430570198859429452986905459616937494860931003568988583214254989349433891807366081522014979635067059203411178173067376696339249773821821291205231644251739348865416821348257450764509749660247086932406479331436152459824913373909647779805175442954095818205939615458848853380299571399839215126470449751347269971515953155951358186335332199259107001041861162131211780434654353676445354978329301086389945116320889068287741371499132082433804275224134002796297758812062669630183457343638898601731865533533141283051158225796984281622895536151372017546122541603244597757871698011429258868334406553037349342740684065571422564015790893525919682479430737678742332030158525913663496682777793344351951365131286342632019365178159609312794730805205786163732003568448211775044517155477444966450157857814768363598788925184836750462677493343490115432004550776989134341167277570109632845883464217159872815961567416732065904648611793877825718939114108392061765842432348282769270071385974860391289226114503544771960574490315571756988470506206486160344035290383669907431267867928179860645231307534930460188133675142974825707797161800958575509458717857742512670171573629742201915981006783704088825629954634392295092315905655999443203044420205354868651071657563043771101365307173304232917047049297968788564128443171996846200178502928173819020170257259031066008603620275827550602588202821483874014066368516173637055704019638421103253230411022261527311455755970046760233444987406577621850604271789102937046085819941160313882575282546497529600443213001443956724476105163960563651786338472207406961739928935383324071773023100465493688605409363175296538557848697237844155866014821768924600877023080655976112150572958600601625267721610350676457080549519376186936249490171264933420267995518877830092759863454184452443223322661878243456189963078079422999369240669550239872487880804015857436105998097788742253963756701719392245810852175764176402823564757183760265842378403102772669905847448608348448441307808870382749573387361787517975946956969801454865455815514080771518954617840977384180745321137119244018727026679113533134036728501462639690073376510254056575159029402060656174346716992136875494127673293784402760818573961792604530939561308725562154814977272913713717892348723337239249966875549558912109941194844588146598925777618543563402202450893167886342490801422516827973622742592176093840926847594132503808710326231623511511783324855598912286750696812761380771025228859956664210845681773796934841965652612079494001964811894416760056331767990451858375100352509845926632046867394200863126442751414937627871702752609071488321015612735959621593248426082854340854906969099286118855854728849432562008545284391788863076680698465647841936449914439197368801682185963973274291791995944626807809289590819349821198196556192729260252985093649831692562160949403255110864456033270342798251015616965069617636068714435063453184389194813030740444216744197667170379540647438232106602220245574796519927272008288574240921249888007704775686349658244994127269034923832620530413996212083959034301124648889702102295148446100741033036200459667387706945703256791243226748693157738427150136422120402384168538621758571775459991206826018960492147108447108220749162552454898405095017267791141475929867359182653055665296816279781669805878946740656078607272258522991658036339501753179054015865503642929
private def d1464 : ℕ := 225839300067809661022252463082427373069731859807131298209747716337609717296047797193665270982280668179586551664771533180420053244224903609430866739395015752833685418631061922086267148669249490563759044284726053800067602901798851167163481419627894216936936348273562330989926887477267012290256287776381155511344465477699576916339176425740936209489641604449753225046515649142451018742956932078673674649253455110007242025928089076567880265916204113391696185726144159633025088170879320422673343288372981146403291790624275936784269569603181208346241013403354847660999914007314706753361695963323399062633943550909482711237993562275565193212576465797381199272934120150740486154590959343549938518794660252404925755358010715868006172065610025237536020570582359012266022733827463651576976916203953269975990961431690069580022741991151783511791986399437914009278461630497005867422719999711851643122104773996770275825396331496320677772454986886478502102756599720650449056325396091445141720735472448583059068752365533608844714467025694304462935111612870350152995602461268738579708526575319880540049543034555466934357122730313244141116897734372577499257695553657312663235278429646028958698962442856519516840554685304523207727320787876928795677616664337569389356347298125258722238625801310386137611353479928931303968612162311934671208272297577762521556096015636346559900977296909264358115906321007665912870830159771930237513455590715297798495575638155632498578054929572123968990919976418064061120327391348369311621424965961797239775684337408356208792463514688519086504336822195633047156792944351073899743001881938163864865623416738136328020399529892401706939666215181847209625587734420058378760879909145837997220959457193063687978080012535438696982243036085087932766336516209786546314808453998413646921660576837067346164698041591487121117124211988568589164955952350472747560957745073440486113637581276329664137824136587224305745563958263507922994122621760220640182376604668256653164128119559830386870927297557000872950494103697983733340246179195370544792658480601733433694492912629003552804830378172728207220057983241249048578270209589656812758752977960057744923626620876721010616757744514426478967038314769412164532146591879867178615333674040264932809020992576830424835475435215384402930446536197036509866023143403521349070133780656186530599342001617186635042424662313846685746760727790802008506670843455888867392916957351350271667444426029335525178894888865545911014079120229553476286305553387671535589411941165751039589121994166312889653914411323271149386345830141559038469368539857672011208560348754677643104284095362443514591934151317226915655349942420028748516183237875551594538262515720144348693344258092567706141336100813162527569641815843017582015001062213442721842011877385428783467298408752305298122685951029395815594330974089881192658047253794362525752705676627441236117365363654142916038725078834107684743737272689318499395437193931479761709655674016503227943770056126479352948730406576387092480716162107338600442630361124183810953470355896632416814417787242138046108124850855586459586249388530515678053163962239970633742845360688099520698489213722253514924868075517718760695700380271481664199626838134217987977872849246490402137308277445378451497359082176764631334690231907809241321289510156169815938944380086174075389745057501823693545544728872646548483939738865040591471496294364519152293881632510481187012553510902822080588927348461520766154891650008533896496688344098883323345745962205290386695017643307663904457078339394174416301761483135117143431742616787305203625810527282096241676898238066708080341282593056815389273609661388615348056688626877863664949754682301018435525973297158217326671112262171240099381980237390872474227378221841367106546774440107452081646908944334241907534020524191736198920568666611662554157377564451743969067929093920561977226455519653543029308219293386956716403554289245005344699455886693213982529594634964213900137623589100172163239284941203654164421327878695388847529476113680023982630142227858770171409745682307966565823536127033328009916742283816503890032273318337599739250282206051572333899860492372305384020046691388578117539117401232316906434959753984024227568768969416297379992951610812302163687940508885218849
private def d1465 : ℕ := 779982761704385606347780354202590239024841054802492650419341859922716319196515638598435949084695281668161283856513006050939128271211338173702451443935270817363587302324413433752972392872402595626969411816682053277970035726806150890727811010893347117390533535178378636243856383165502891656990511125477215659697491034344786254188609432967699761058714303039937122603088920640030756009857011765981681525225609338016003268258281197731697403807409201631447138038620345423028513956990286409513559970624600721360341711227591956353228009969450951176109283033010256570858034842089903773743420367104871730836369240576531625714834327667019623064282211378510405918681089456381052267324405319947149232450658269334011862347272154782502014207187125706240727684009295818166254759654537713955880031715879529549247160469680709800410771670285398762625428713153270825981012397887609697820375229338908596885136237948778352581567250394872707910866110499898485029365345831243891468098927378912284826349868959269375959882816165621260939197893823947878307359628820814970943504536850145036374962395754677813894658452994458258424332811713850484428445229716911983844457251973807075688848117044180494287962193562299732467874422712444570260512086088979664220228472270631110278073019798696036303379973386320412206062089957193790926059228954819922834087241392265096549770893819839355298090067229196144754773717985489252070668338092073338501822239805219759921381736548052591280591808394717782373949243134367544533536864667766503869358708224038612774321353450885869876560700592155443831017963865932726028168408274812040022636741775373038778054929488599077531738711425091319161109178368382734493657932382456087816553842754182857404972663557635458786025886350407752727782110824866832066438179703934107559463998416976394920272262543795674849674480260861427299535790879894970930320338628543888021908688565379401938530465157612369496265380309731346004743709327775028412232815503508477675521712683001725469582178591866729404761492984107980648830242379811381259928314012034891752798669326890858316138537040145667478238571013058478445880346408636548115003031863960119942682616238750599718926510133772712908271321466494581893117996219663121026334801991398966579124208473580196879201297235135514079895726133753349211829084189483506433610156579261320572656392134523786036955135439414957383285761229955345072396077236541572176660369010082562770560261212434727074810822008977570465327779584497368127318346117458845116608031076148388978021359381689169970015753018156048566820835991941627000366132348935048650258619456105160178796007386344194980482835961055059828235413386357548395842183286273129878044536006395268945936451281876348083631320794983941546683714813993816211549129884580707814300027220170935796681013271446025732575245005857563155152525112619189688090246702958695668776250712349533632734470179498268166725193772848402177027328125007807071836839535777085826639756943988292963977816491377797246858077268310987250060843689407384215044174378735229066973946628674222250347259415964599037042393539657404421116222011854805099195029530206884332951734166430171772536042178102188476768508412817679099184158306798725447333952827751472038873739217977230995944865016280745261930487047429052956736877082915063164648449617614498687404118056870825774493188349988952795206011160161993432135970185632314136947137004172014977025302231265776719715951666652306414245162597771558568850285206518730405070192967122277843403422177215308015610434199524797076032207998022736986236744908712463354591555452156755337389944108063967522213504639182052661879281898574838540339322593080675263351910270736107008398521756570012569545243979395178126741521561068337090341797037424076051510328708639437895702355355497950901969203409572604753770288956516632290740817431868170528934612332778325044362769294284504530549253978157196308571755294504793188101679744295095226908873005116927687834810727168433156771866718179962938937845739545492914142887533754657038255672601527926966821859802615200868244709189698473504679019725544316764139754882938437260222583589691210813932941616629297419561482598880737890065002138741189697886394416268755493957789225365173221871439428677612905398801869387796608810096339871260940327555587596998828071616850923212778655154576387920543192732700264591360268708714862748550187221822560580049781139584976796840767210253731739401190732275721748942008726949785281598317176541310244766074046887094702314907090354921441677134223084940060079597582241
private def d1466 : ℕ := 7539979402402626438591528901750346303100196313897678479684253808422160245877475929358001935094139804122048982376112404376621637432914232782549480636482834187668433044636934235334434529770206007495237966881741825803636527967135338623527488748556996904272157008601256716446422323217058115215439140730887976553132414289790160352910903343790713875990022741750269636598280637440951538477986319922188722719823935902792400912890272564699667063894787862329473611627499045692802001428568837458198055067878785716426589448332204065895438099779688256026962126861518125474392629735007180111871785289780240234816085168899108175424512671201159007857442542075815975068841773616525454789613313898210111297366830602452813618239792795766291889796449606588834040706370231720928558805851152225297305420224481679559478218775890615009721654260940167407485481817931025588718639104499749993880382158643644406393604187849147359878960921306274642294014716048648710216496626813999077581629150244797316582615722229453934172190191728087699853302562757357815612939902924015391784509519304373728263670320660848083445036728573444587990820675772406957141181558511149670461726910707502339055905419002428920225336605132113366341497465995507863575277403173407516304456238790451644240488292063569538865494394171762552277412469034706027040465705733531563462796237949651444566657226845784462917382048404532035458101948972141566006514645880718270838945063001818740468492506452372633814446437697098723369116663026543124069869895596254745782427060726136127790848186750527719214232603353688563873731418294828739874729866157341578954042606641955245699890189133341019379458591608460929768328280512548893797585235007838227333783691808796812235431564016561514761019464550191784173474390577901636791800507263652233234145037784022335188891755400643585043591908512390478143179213666588992191149449883895568011769479957265838448878376830976105494714616588434604820726946306473545135765071727315749048110979174088959620909764324093153507758683220809916093614913986397645183215397000924836770747479219565751178629801465024180998189920138572201475415755594585051631193974531506181649266212854894548197067407879155037460656088027851824189923119107793798461004604436986841976328269774701524568368003832671658982460367398652889721163566054736370690368518708471800122414104183459097769343801667288613956306853661104099108707989248636716131323751457456682409063239431463311859111142226612482487518707141649037780836119412900901100893467712242595917434959277303748838211843069033130045068311079005641587334976304852448382827487242988998133538207148194213348132250717670593186316551627642076675353133259810327846349189216463397975639823121170063291900559161712705615498178969988193830068245481974597759431853528136588808141644137558206229554765764772196429332215854473776120279270830801510715434952836438236564950585342873999482130317379579422699054386682487396022163215303226276702865261028902516016904762708445663568003619177984423158752857149485057779478123421557129835952160606860961440387394208801596323001059827962104946253031708473852220163156070878426711960656859985087487262612023061514577770550748606499660429912862131034805826395892119845859465751992994300900715895570904125116655509143963725183146313018503954390666248526872707593194971182653276496751887664354286306583682098698206151683034035080798679411654939944854890663924047706806737212327415911415594640710173304170828224788427211897895402690794423607053587371512188626713892022752651173982607503272084780418168624193224350162918646540617527435488258043880981757507671726783430937993504106664539730396231842789085507042266378157866775707431867098782059076233540772616072391696545257679097529026712171570057346390666221232601608559668585679206167757059506956860141898069091166896505662743738706525012096338954505396686538747425304132688085911908992287348141054954542838468672894091635197165282460040093833855834157561736300429996733735353241729861651514967094010022337151617342660908421110266553031767541038426332094846410709151327660681993705745214140494171239583135561092663882728153440717043725896260580821530545264268849790723005039832729059811058494799952390268865015647488970688070714323737865962412483928942773215422239688988687518114438033894918970312889173485803704895698548717009887497917167620801902300076697727636771489321713618917982236933938214184617892485554886920049009020484523751770780203668168736024517959580920328660486506474454358267779682067659197709481121361301320001845128081741373598313019254034885738065023928329331255617445847123744559216934544034052600137016642526619953546808477233333345148460857342171373170004057869040313902420243464109869676979689766497306832615162340290339578158404448732909241163424199042587605076581684925231115015471051241111372258546252120356712215965221224475519924395565568410739303297245097730451456423169
private def d1467 : ℕ := 32699218907428407369347016786817929790473509341271550290548925557615830923083688090779180632103233110794615134699378643501752053982617079318204004960229617842623311991289709014944180516608740778249987129426470708922355900748974046416537889397896814966056103669475028539595964645430601343392506547493089546667490707981033422826100064633036694749025305856903450086417785989489533071002145947438172497696436285832371840495509195065618007683033324969561316741981699964446057044685437469326433203089113023844880700770579737282777004738214664375953981040575018886605871049380383060769135101381459834977407718449559561476611061171418585726102603478892069408789322289365838222588981244286192237370135212977245305570115336292931374775008480970026209710754771780400254859111456984607564642587384317850099153489011711943905389086907866122273067785772657642151621903220050239702708936643996831488058304630665712135229745960806532608139731949543601779256783735491799092238421359356817723017020731933881699339377459442833464619359788635702404886218031806794281322923060174965631089223160138407995399125060676914666684290357864304746759978404534011939131710597047416410360559416520324011878216648225042773842704432134975180113548628640579535316162383256724937545499391992235294307743396927854551332155263964538094344971702182566586591213762680524590103943591358837720145528600086832082779257486145441464822737321115967509789381075782569122078822195585029429225862463930763978093929355198330135188191765644470902310870135396624426530202069999867963650400947888695862027268608764396067409111220439101992944611599487414094697688622626407669686135641144889251756438889175289564312064345918876614027009151174519258754277682597917953356521611201202914444539654878059632502704961525531582545506512579348067074493385809897279494568320256286274026711885300217156863228969702287032708952263554989212738957159185658063666631982242020003523696872391606531416052580150068873810082943083119682956780438125801019446029657060375776816044326583334496024233609629096873015432127360148660279265798390477049128418664070189971641362679087760238297329980214648755924247585696008876432252601392595432489412077523494319169210884812473019897416578465124784800167448300672164340286601805635222961191090970849128769055147451549612545923265995909741015474932592122584679743464061729472186954935559416873088425195807793054173083780740328809101863421096322803781067914671296942543629096289297861341407021389992721457471684779988227585404140188774090376743988831002875545303852576651831269363240280739459311580971801853942290870638729435926302763442277258045269017520072760803187299211816872245319018006080536414148251597935155644044010086221709820234317916251351208356544666981498724882023956091688837509105640673917474730735271907598094803453947303825924742255418717998255259526435051848025182808518009940672283082148842823995245943685829029467284428358424368388690242281591715750839494630091132433986373501641258823119682767244066492915762101208583946884475163740781497930182913765762168140000189168455357043024590683404289813020433216328469156064837672041054061580251705376549161207537777670234246802094375541888190343022080474716598364324207956763510032294765248175409911103264527239482264013359251308116352265833606606474537632363250419906018541847305125988568378561311553827750596107614564304746703325522154442578040384182789570524848264111903683789526961296956270065664898316078139693896309458556386580551896113129560992588247984869554058772493370547379286414270044242521312782385774763114168188014533878306619617489635223785671418662058505298444441922533678726679597355249463136303720666351609481544123668657057980968277142312104230598372350741566817112561345424302767698788933236131208070585383836418254704171388350145834393670089445629532890253098122930958359046879656752453931324306154016175497386412472905153004963089557337505316953648345793476318261719543109769581215270983590849061098986564915546382122437386141295963859712815730891066079374843799041793384127522201255947396343363316679807721730925718769776604273682063709435066795248032370545283008415477543222471311338274224209752407692152012137855295664991887987777491034268592820305642315090116642246282426966681708012920411684643478726874974233363967173897806989580036954982166888872905666575012010868126140969104687040225806029208318847432586563138118564362177958967475251799803141769362920494847009404026363184238237139167542620985841638019841441282063869093901336185091245678562561658303381954270081164085719843969671599531881824323950993238215294753720643286292833433923536011783221082811130946081792998937916146515565129515051330332371647152265154645499241204170410341900887528238935304852038099837059610642533193708014728138417299904106673630022239803969682135099753963969372748221147532527451597816861110623041146887279530954005146428960060497628098791474123229748290089961128591201105190128448551220353061773230588246537759731825449352472518126543408364700853321513541600470720602828359499323528800397717563544739075172210819792738487739918066862206036420244893055758801521155801201
private def d1468 : ℕ := 20099323217226912463915423059402604817633327930800648834496624009509489215402844329996688528253448758406620009360142313761758326973493197835412202120146908036627807705047342711509342634560377685632026780916979580349945361707990686721939666512078303675526296669965577793378914228339276166398258736857935682161346337740287791264666442495653555199152524732780317076245178702450302128071348370928477478357865277683287448786840042424542702195397198470115272216452373198282257482885839415503197772413741964420407457088238903100294795395510569009245444745297789005838144977191237777968411913913614360106890212670895343594099059133466923008644176808105758965340580747122280406435807590326401513662163558154608949586866182441912061711105128995065225843330064041452090255762367922626566385516631941106388563481853514313499717480233039079624468425147526299434363828437053958532931421697217048041657475453940656052519122515721600097666868004286095721975806645042245331029955650755485603580508840252803636122957827051028472612999428493346885918919365589386625105752460336721892640143897991901588056775592146484086107695959211266522404755448005949009206204713273032967872505341002723473919977226465580888120034540338260268044921959828368613070401590538373713744748466418883305437105528423077662199687592607157610296787665203220793907005496645678622266827795716489642058176575591917413315139482030618630089855491857378459579477751241356171490363570180656456207869829469777324716592497064608803865505394627973288440035190056986756151626242241581049206432292466146063109825480485333024022038731772670375957545074407442954019113360566056399847032880229072180041056026675349844948965887408912602587832476564974904138819173183846358358240378226093130127943912671006508477260042571037433811106938474421861856630528334497130553805249065433108992773352990033465456220003527537491179081539796369019827464432440604854922287109857646914234854388589879334697339910597197431413356797723170898674265915450605904071577894028481480877766378895823106769078421757572528090314369207402248116468610224228986369932346278412751978527228570926686330555508706004450913208140972679494653400661136386275912103667325303618428559447597768108226012435418138638963229533829350655145193766242995368939686540907907017251984035552625701428400475800571038862633375392445420980906729142014413909620923858024901770157612011737119556745167270288582895065798236082652564248062632362410408243383194097616867692249667653863749232875444343064016707443943287321652524655924251970987609856019199949040462699271561519313277625240439177411340751752742921376848229638195937619607546672301298991499080329832901089023574838485003614501813671580525226634103840289446580446569871315111239574495131239136410352455580256076809438361203068238690481279906537878454655879059703200951576557539510855623118965920012551082971185798570426604962911160503157037846819777857933698237347638899047307561396464978454301875828461499536955348561130426089524836207632780747309331557627040743667209852438602423332686969942809398045249906192807575608731193139844412566900935796994790622804128934201170291973655973304431040178220580758835225143145000010504033009913725178378534510462269576030734594554387095463911775889116895490117233715529310541186962089117663760356418612104757026588399239546270647862263658641916282336208668482029467373165171448765678938720460926065629270781341285334809098247421618183706743289732129547152316310946410881616490996024831962370672328944060633195681865069746205404230530965379030644818719594380655610206082785994248403523153494643961919020609513488688087885857104685620025589419262542695289340404690380440573594688963904715280015425680319633211585897067430971883528491754282167031091164527782085337651811665221347947893108769261111822947375648899488064206282104477427374469997848950597364012191880440367820571103836008605920430179994034163246898984663117433896686667470647597235034840271974048044194691147525547151211780293410856015365231459440061048074285234095106905133438158164369680347485645634213735075853906993061258723764711895588590132907937488788758234591207339803863099848889784557001827030621342409415270502524451000260923818675035789749278051957736564382521243549248064897790407517240229682828190957524550657325755465238620117459107789669736593539325370451264781739099375341848420542817178075519764718324744442148865672781287693442306283710488803072919595537281810400712234080714326739057167033357935868481968074846161331675124665149304683257446447621654515573371807896246444551673990027687274418004726152833541483163219942275258101613808911637254660019150460278009068158637583909758069637211571373713787862041845562559793300853255619361739038619302921430060804937328961184672622093817164634112690577883069797784067945024773814012088897393188387276171378013833815694552192630105783958524036020028287822343797497436826568169700024040905632212037530424728936480122310786322084069530754958233834919926211178539522646807948180952912710069946383419399000850975968320239616127761367406488337179289019159424177150732968778581572577470340869961555292871542119132954579958933737433094181865995670376160453023014225134488810943504114721974497880199174479136665491867961876945857744757570337710109765245151998790817639664317257514434225360573879918663235830919843001442883964773708610740705961520620873467318858801098800872344386534754026576004056683457880270203933354818634963977133221182067235222184286856260404455240569298537865151217866792279611417078770618844068541448544714014202633016134017425628771498030790583195775023477729
private def d1469 : ℕ := 55848738978519267696976693910860518590102424020541360398100051014692243659650760367711276973512692392722618538082317707269219721498145148381291246833707477805290110587153485036036166224336226377078783623486144773557041855167949504668730355181012650990152296006124988400220852847868978867040150210971345226461153341954200785240396855690102605524030688469857991141142204122022939807046945242962256930627152998313770072261978833186201291420392114808112010205807005719038303531783491974494128404967584746405756732074189791032864039829432235401419176356765940015979318125201834844533666368499576028410989384325461015212495574770910402227547264850709868439785066310496900347066880673622558951827310787431208833911320635240414429192108161572175856573012113194831464459483655357504513493429401310657326489801894502269158905830435078127091694939090824930321514117343401752853960758763708365871346982502249524291467870895278161634845202590224685374793551617033406179577013874237796724739249498471872413865807012876802258215577964034882057476274335587368378247334535639663481214912305918279227105580710012352969803812086842919402161692223737514521320099238026225004840167839269935363793533044292765065034946084025685571826595986880621538209211500262687046630272720452071129710470826121866425089052098486226131384283859896292785766478374029315375397640269114603725205552287900360924137734572922461489296054011573673699025011223016262107777530207032769729063938386354412626683611970926441907720198603488369013872817932818969182832280150912798779567252609908169217715983303546423109962196897567357266468979581156131650979012046326277216858198397205297067229269379998570526742060162425030398944970036736498551845081115746971026496501720392830449497091805672962380332261324737950186922148882404747714720345628028131480164338977821126788535138735224438826989727598234926948019038744291758256343354931450159193980770771013570935902699634561128814946054168416174984058451158689846165718931408121960951676933997352435614230356888262556915767560543965239632373489350564890737739213479762687060791894539361248254281523871357149298312111931844783596238218991617779010600154089273150894487024390552729536359450712300684961932056693996261390332252739732541872776905222749263453965689774721554405896766598261052979860927466062076047229214652805537663689771944792524556306981603862071374506310271474703243757199696836981731329950045908300563388576822459198477387994798639720286725788120636881637106239951986778699016729005348543433855277223136575730494183189114464454238435728506309946726222918268517152654755638972905602318177698995483494418952968609690067846908588098744009813449915242533257035284713232374491426865196118045918673963990587214629945867023949783755448225667677218493426543761534670412144258604434608170297620603550002572598850028769384719544585568133001843560557505093425349978116007475530096537175948681266181353395663586049273378320933142685885957926222100661158323453061078942156063931813875613588094100581270249053464067127318596444187521611578780750692418084562790365656284204204257639694548640932081032053117147512934576222032417653001407985039359024047431560569240630702769911522978542879179846403806938804871921498320671117613460546052328104214802040866456055743788577532358744024117961927759197699849857402469569530535314909104006513410108556248521590048351258707751982682953948015228130229233168332658509796122414055969770243174445049045796650824476889947971441047089743661257016544220112560573046647243527740486975948354128745555142743636651595929304299827614778767904002180661212254997741488186052284876478718628488038679998848793255742976329174093902938720736802466882049102648062064473598578076498205141950574836287048020347545493599158455181241291997532061451381058060238614543686490535125902644444988596097699209631567966827313502318866167239053551190591058559330622440327244548033336162392876026256189082724123348683713925722871519844693738479124938293424366667538330508431885862117262900861420713144346081772020747400070847499815949612417694035644498925982401568552350277605474925729368310644100488296528837161045803395486596000517729239679443641353763889639755180414094283202499883341391146497064877219961430335932364528709146643628947979691674223878823048986506089531177218197042482952084580904859045246922427399626046144102451830562485802605131461165500879563707756229213001306209817453940598769564671099519117021040214769689830803042144826827400977849541107449298418894987918026418745970034356875512290517553950989478985852063655654544197518121712408195765689186879956760318153560535359973468956871315609399529461255835655633272845311457207141385429467267197008501005502975628430401682891795836499561969433642241082858682382307650816745091936250474238775615189761938527992769480064866610950265320838428074389729410131738908598130480570322235013644970999575964513534087370961757326657036234083244121686176887124727040847050210095169500689391805538042200195583114258237106173885475053629676042018669886697284754362782653054376834877615590121686139297482064440008686658428903058741675670335473756758790970241082184927137842417765189279236196359058795390319574134258257324738550927476329588689270483192727497350401109212799499497704407053147689007347121670864511359718889999641648061083442763664030568898457027417519271671753589794082881013624580039990325027998896735344273195543401326812054929945610276626634011567835733209200221780945111286685782236468501022927613174476377206524621603486495002071470157835306069316770671276593111395851835796193016049141141605530740312996619899126966327640044705399410808287696852997924724464212937312025850521347114201516166308915062181127908553864447205117865631418478463411248862869096074231212948766860492492457786257435456080906647608475060628342785209084190077319873326121381067585737419011287424173118087464534245183010699745275680476658907736276324552954828826718204802155855813402979449958602220460002892367547401917604597825644766669437218546318763480119822981530051078143087303963702954306888136692229764673
private def d1470 : ℕ := 45411128276747772896505916774662529542660031900783504590638755307285929494483887464406624817060750860954105613499697555743671372855304585520880626537334753182510400476310110023341947620614770835165026804747991762605160118905428910377633929856930309218421753836990904904100443050996039839686590730429919417093734517554453614653476128048717406496231424148623507122327520430173586976378748151473022619262827159117011893279479218840855169757191222069981483336454302653132082155426723016552252701275412246282079610499303222898302630857972218524483332771077984469033078928654242388571966625323209748700452220758753174610187050785335933414695101858054065120947668239181969672529294392381251872456775675519266466229713835853787356900230661276622778503061387880318380994982342190492716568581146072452143224506195821829595854982599843861840063231104974462715745026574166450200214179307856952271817760759829383865623168579650884721512196074006839051832583873380674389519010536797419744622759664553446186491418892338305717629003698169318269986039863906275374962204247458935303910495949959439260688536944053793627558467218218012599373204511354974108519793033589012296465289187494811484362579466034058780861795070385491256772500828728186903584469757441950281462202018152210466404755192408981348323781222427549488754130413613511465640058792557708342032037933528070132406905054114841505547162648164784816297053572138006332133249338151847805836267452546115380437251086973376750273863210920193861177225166726367384515028033219105123460425093197524179073278426726392118231645542707869779425517129254301104234104468826520513038388387925797972041213661498855827682041663126260330247937971953805939192336994427496980076894586120300259670784556247646856480137391971553177265780192215729192314300385537958331518895228279101228857438698650208424991860476169047463354524397667217764384585285791698200958819488883787357228071936600218160914974875406560824071517183872979848486689512117636304298261658334404964471181733722994260140867601636406747406132503261968620696259758554974936562870087489609978632377120022387713038994544986659646894117799851136666243135893448368485102005018175197746280706930803412336325780806063120818110897185906760919374970014777568672781941466150815049296637805136928310470324426173961996580171491125203774340180442073171355863798070029238012269554246483378919293330556728562784615466628649620900900739583760339652134130328358848022805973440245303888892376035662171980502465131858192999713694047813724941611873335568780435286629062581011337680263180493096754226886083539343259832350068066956760396286538202579122047060043418249139081579867139327318392782409604649746137638856797106867843012419481655407574997517473820147184667625345392273242560482156668311703236856684553589136100718769770841826153328220532868475580357645292577907395634653112653986026299882937807298212652390305280003569751891769769960098305420796432980390558155648050201245982821755672010923332907398673603961084144425665164858440676024789478742824430265107662981434362619825998601922391279005559306382146660418346033825688823957513509918939743131725014101227584978867669163633216231452923438508949822272364573393078990127034688557669140729997148566766780948990875052034588778518348895490461901826702175817023913624496840650283413256154531177397085541631286221094675330221078021804095468593852489620441864100147360054057749590641896751687514988234519081292774504934995786356766614085247459914077607818075929220926559158691753267630855939199910912067076058910553071040268432152638968558810956939216933781236875017451586736407524146932175402098598129881622009737368986002416273020493822877444158178192310631731421353887996200990733789233312329432377677462347278492471831263591955677875356654741696340377893857253911089607052670801698752851783622846523619982753304673217487613719066605270347467409639395020092485290383705602019587990250142899869302796670869767582115689057166144748873769614742145219292823895578920735576910541330025987113828060428020796161763603774800810319700663754916169439323105478100592462377502498006756334883031145763027711488080753944982390271908954031081466155944251771405293871291465974804445951316529198306917279094846945719112131025670146598709078640785962691818022967474347668750178657982181049590188985536118840234414004334103648650505749827462936387697265522677241031458422886696614636973777368467270886927930067498713090259607330745053988286692222072175172187997729521697618428271876089619659217390616836772705480181318512519967059454761976540315384711043312847470837135648704506608041885418008506647168761801823062440229311780703530224208076660631562185829510748218864814951407631560739945872503498710186163608319099179907573691284596189963055229014617973353706147039265078427340474345631737052094772921537254625179620395686880954232223889901623949505581414339779056994836441567257583337749412816922702912543923047173891495534474785065722976819268492830207394168898809056302392337737362175621885618276325811574581022866308391161422124659192110379002740889353595632813744203775359959119248841302743823386961830130552316190718781478933093868959146917935204663349687776134996914083681332519519738709257699370981835518461932323907624551555134139424844002043659887822477517895080250351049250860865235536737557225501226739970000087220709549993296659021172254799860367812606190933235021237497401227631069981290812681172070160331089592365238282192679889577708759820258388182551867535781748291239367858387131956796576341319072356925044857402040656313530410054327165159520209249563949736594062288887911992534254275821667477120556005842233627880184713387465192518230607421678467518681267837709638436607497650049144181138760449436627168497262396447342545720870753389813176226017802615851136785562473675802767013359645065043420889909044980144522316952721728492336193506702821808593586391685495090442097496734586638846969488642540386312767282857031190905333100674800092993904962731822847432926462816599014290838507457227991894615498039249319673727401949376299258574267342614608398993533756008566500838188332720814887897494127617051532187519384125584774255475984515309317646668262800667372177249243184459230894084000320665065814903892918297657399992220997954731590667950939549768715546394369133469513803221655350536518436586660674132465379684028318442967814736458484594549519325724493316463731565663900187912192717644906805672011391302320015847539859686597431081508251250691417673989908305
private def tr1440 : List (ℕ × ℕ × ℕ) := [(242,d1440,141866931890278957588575019476612690679178491347720816273741567791670639881439092059590516196163756268550244189125755644753176454337332349125676563181220092674463265886754586239048767971521184963348156201480080224359212604224785631327324343589042307883880780656366648350399141301900804276025908581490170961411186294500568793208405182279478844725575466754957732668029963191741560039454876408220916352453792267809655863725098733944847776104347762371945174227324840414818484858811638663754833618828135665754577098467222710108497971946827286982854722671087677238146172117714795527665987081038773441491653693608013538916531170348730022348954345778845067039023538365201007406708723369510638908868848424798762262924734576548618470541066764742797543395626904566511599578228977797908155664162054506363375244301438122766992529091712052749993483505026379047267656688535263049047365269594703934738189132717966809249116540698572338873310046276738768527721100732874889703870491352984795154746692265895380228297129212875403422008934076272206386371968211860224891152552733270245124768471813090021948789576356387067648430119305247798567975181279114161893238480449161136546251341824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1440 : Link [11497] d1441 d1440 :=
  link_of_trace tr1440 (by decide +kernel)
private def tr1441 : List (ℕ × ℕ × ℕ) := [(249,d1441,739684361027974134107393032796538465361271451281429073293906136559496902870350724025963902399450147005112987259842236002511035731145738620106730034338234108087698270185037363834398548618326653803691812620479818106713750651336084557878303181034477827148689088042163472182693003813564206792642307644179271123807307817445631228625640481627375550409463280995380857963010421552334125027864555172573929635329665028216656669530750500975163229414062195313966315589427675522236082366213850704337234047492657590432355652528157744168076527140858508143095052554941722733434596686599097253950606332635276036659517344173981893629223380109481895582022251842984761368134443930306640829481852958778425419509092060106672457747737625033201799701244722520419532362621258249001603620931283729291144341201040497066193110992484664689512159447535491292192642746745897366759658532233998733753675507916129205732046945281869539399353096120093384478376361380439796909026828066846248229636331465060335174112002377311629436958607462858301342958241652286657218244091277692180966937623538105986169403670742027928600819505646595676117839406328025548701967027573064726119147942214721971036007191255135401361046842043594735161638912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1441 : Link [11503] d1442 d1441 :=
  link_of_trace tr1441 (by decide +kernel)
private def tr1442 : List (ℕ × ℕ × ℕ) := [(255,d1442,60306018884378845178647396910357858272213518656641369851501188412893478139734917951955642806875578720410809510804567406312908642063618195501400315771471739658437511632002569167477720936555071627865862699020253742172375648373515874330650375420517708376768628016996677993290520094471048903755295354979251673057732126471828138165388303552696361931006490986426346543806739225838821825894308509292642653566901380158840810992088447093817114846144115353382825376420379247888759629429362523306732600099487646397935250969691983027180994050972917986853029118977855085094165497005768394737335582895646255103435841646485716386965509056774519266382910709836254674803687288861625162474899389740075735517055510163858848934599323069782365480395018432087802051885952974469890931908122788215462034988580490463558205530238331872269921448144332668760803767655712852186182929747677698802485266895630782994615317914433073240392589108786712828624267726044267269448893568165997140732306372019208855545872186071952713839425978387115830292536394709496547051694185560736185737345749916945129617415423117674544272237210907605017428885379539301045548158780109611995082318627251448423835691795548715549954470469288016109622554634520668620433306561421115401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1442 : Link [11519] d1443 d1442 :=
  link_of_trace tr1442 (by decide +kernel)
private def tr1443 : List (ℕ × ℕ × ℕ) := [(269,d1443,1665181864583562518015094366000970335837158736139021332765130673996825918409875188603034155296149593383761671882037949770709532145050717109388814383517953706711816891247172675933053357161133946374661954283506595261505671117833647693804234406478808728157970910954943693660836900524464384765824298944668950817432891094291888371084037740287699969080357386604861168716846554126619308213044553167121142510826892120877909909793452137143946821922886857650094098893153990921607349449967556280908066184963884429363725432742574333332812351289898455216066215838664460336589874538921108762969600586259344985183748098644650031712315980679003950033784425268777428721149431903893065113366387595132578913730568566255140241481448851331456144791823700405442760267663732019278607306069813152038230417631825584012631007825270725224650269314723060605030473923314084829576404458556095083396494409743099968805218125015670732676064273406005842574367826671295881618411206963504159634577469658830273001364175376712112049502090326448773781591606811338055604718874973149195808638910048555733286932226112388820354188583194835921293092450770032889932425286050462751951294825672136174481837868252824740905167517694572061531809969811621459671486197029761052600845685339520724916812554203645947413436100186061018266363184152579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1443 : Link [11527] d1444 d1443 :=
  link_of_trace tr1443 (by decide +kernel)
private def tr1444 : List (ℕ × ℕ × ℕ) := [(277,d1444,597863684310571272125717529595163221101126114263691759820593920964517519596815188807334909773235266468451537920999682168246752863681436433797013646245939278830825828044343507817661351175359162022386728056938585022730791654882906061610750503696519262062377109438660664287047132081078459055531186830225566693067450958899987623792599580248682148255174404705768920619703937788234359438505348983739973786481008542121160483875366717359108002034475149719723939146003709263318410589381158974102040490335379351746485610899503184134259769703392502052676122565417197487774656264517567371264985602450674180501968221254052006853449898210397988134788511214831598962571973723354184322766187178654571339274853098705904232937542146832622977268792374118588297589284298265991419908168021581558221516669395108538963853182119729917816342066872103040612921266516467778781535823348336947657207649405471667238475011076681439887899625624990127864247442604326621803913566667707235543730981376904384268326961444582348183767019800600858129697292455290911992408970662431883012075908153857959100596399995100521809473840118952553829355914403255282095182404055344717425585797980796184587293961170326867180318588594540861866570601631338851723878003375659083097671354867808632841464589152573112148784757821031577250288057412091693765676268486480829987991560676704256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1444 : Link [11549] d1445 d1444 :=
  link_of_trace tr1444 (by decide +kernel)
private def tr1445 : List (ℕ × ℕ × ℕ) := [(282,d1445,744348281732198999561822055746687452610285806072785407569676669293602744573066448913875107771226621241789857304344802862704637601156053224602561304373878289730839256543617315423267400657476733351351023694846922378269866179871682703696526706218056377317010303292946630860100606244202703793726338726322215334386727038359086073220160465458572350745564136758189359464115676819610348224338503919183222716376794654043867844545845359842233071395950445398923633033982723586114062163796817879991815302681889619444812488868952931422776365963579359408347130425350219251839862737709065453427463609678853222774239606345182862104933882376559815897218898356330847969058585859763213348049263701036277901522182759461853081637066798147289851544762206150974032498693472416085695525698244940378515088148678073025571282570669907894908658736270348917869492663759763731987107388965492894547599858379601935577886819387856930445624331504865977291301640369643611480425553942429340594630611591932565688901771749234144322353848214338452420068450037570163352241643053665820888440683992879426244241294937240452093540993865032536293002054187896905568334932737351477275743534070193909982631089246075549342720881377095919966550331087141760064512931874074255446815128409314181987281046365346915168387902892243458051485274471721280730672074578094261058005645377592163144274635576881244798997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1445 : Link [11551] d1446 d1445 :=
  link_of_trace tr1445 (by decide +kernel)
private def tr1446 : List (ℕ × ℕ × ℕ) := [(291,d1446,16900229094073743743672364857423024367490338369137182290386427591775720508197738355010937554504676273956392207549727745926303305648792586956651551130286821439371713702744924105147945989721452687733528227164447299666545622080393810737373603176707452906449760505509997906297560756354970066055799821004657346978015558442856115859131776012693472824752140602980135099487845160951557652330098700283489724638689192214208127596072033063484623057983372750496329272526300153933215582271192520171885287117291275308071721972138957019574792785125750657562233137510524853128290207721398895401123006094823049146586701999758713832073733129542845409038780496336178072828745872643812855084916708791214185214411270046281479234836342814307160825153345001854719013965691670178220669802885296117533151072264551062251365711831705770897614174056621831511273090436552165610356116633477788237211236570203497907068756917207866756215943202351094047113088375971665734719601954790547551415129852367704314709385899532416727528861825529026243804236551286343321487821378891888703856497990329078141712816958777251029643514988555055647251832525423813167664147157535410671050918523625589870656917598919944618293142122581277726428528413765926523912045022697192844037640014129473567966289744197916030242456096147565819815834063162042027648395774441961247085518798599849667482645767297450780146863615843853921057337815659581361286386614289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1446 : Link [11579] d1447 d1446 :=
  link_of_trace tr1446 (by decide +kernel)
private def tr1447 : List (ℕ × ℕ × ℕ) := [(307,d1447,2019586817637914097642013008243761431448351199412732907638089701467402141568854194781102385765747509753768556336642888219465084602079998090194152744855667385069162866416997732809499853117025034875237523486249569502523334711161973020599752117247525544555628232837430993906973262837852120008494182561677116345840228962391966308616375688923945408473994948250682749186813061630007626438715007123387505233987167705928889405060960543159068029059216708664131477534047400861829036177311619286767330535736538407839947733493082833064064410471206143841711960854422677484051890127857537216031488994894571485009218841266591823971611743155926462405032809644497217164327768705606573966626570476636404518741337833265531272763235744272165447386362689398169282830597186157187659673898492280993481242277251098675321995165871936371551653436731866493429673663147889569354101443601964038523102149679450946917264916448241943736337184931347022178136291506454403435874152127245841886554564163061881692204145799460381693976080506055616023098906093140896545509084241255194204051427803913375853542503521809256798836107943851514088112825507012816192257436385270422248778593274458661041775313660744546628022701574630411344183865066388842823088518135958893188510817144209506733017722038377579661494393111513218352803195757201712082857327452603168188344833981166238800838265766309339243680803411315943675678228289978915135109168718872510732731259525106734605838804390469648400795789176543626318770235032731650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1447 : Link [11587] d1448 d1447 :=
  link_of_trace tr1447 (by decide +kernel)
private def tr1448 : List (ℕ × ℕ × ℕ) := [(324,d1448,16171324048659384300781776425255557459105394455126624113893870121202176133248422233165831850323906204523638438285881206582237583210014232388683547740616276713274791913128675462970259037057239053490875037792058435349521674038895562389144272328476015818730864708328809951138293108200359320701447460693020132509828222437197208411315880170104912258590865623352469112301630902951566739508787274531344099457217782912268555709894789422504071284086590680365095596202249297918516509773864786719469275875644138012323555112907828525356847780051187253223183408828117809001567086193195641383536774963977581174713223289980555640459764019373570381315033907251964244266182046981696820941818511994921737867433075300345449207716741681129155220592210745789504549967162574651841968604439836677333751253360926142559832585266276401072276149224739143160464563402423387920902622401969189413161585186365629301213126429083734258795528058842298102736443639162016354423891564898711013191890361470907227717598544863121496822294962436849033518763864774953467113507465344186678777729261624255068933573587391413874076448717313859373806158018950319486086030279187215298893932481095056259863524580576723938966957240997805306177049386947131307266860116273250205735999979121279360132428764121043047858434909436868490172164486769505917488618880694422749804333412817854707609588831726949748831061271526674834651401878663233135288479722155814598017050890660817164759916495573136259731807936607171257561462283321204681156628704267306512665859523571467558572175435298910362166123271485710996205142023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1448 : Link [11593] d1449 d1448 :=
  link_of_trace tr1448 (by decide +kernel)
private def tr1449 : List (ℕ × ℕ × ℕ) := [(338,d1449,460198300267652490528568477203765567319999729758867510045539750424170269333782529932450918673409739403575166333212999600566342701498208784031066274532967737645295838314334840838995516644264396065107893004492247902150156845788879667599333194922253707754931579896606570458425128466798178454952648813572446611665727452408950184426010556894559424965756216568984416477994293411168821346604566325989871800895041328332451311924787177448312507028465625601625024803636392625277523065983138994558252655366538656375448000283809657878969902265651464876856849960234196222026561220857188145901930304418384765421460880726275217630507639113793702903627017817853050372610851472036636578231178984287761638940500453837559276264268578393491740205605780487458420833141251938091029707972829214901454625414387148589291840455299293807413154464570600352334502173534441225495288676695537493631704802948607543864807519021376570603715194034947529053152890988744103747546804528910345760848533473819923712468039294188597860425399964121442190456962607934567430515675945573289726208818718499277492712552996176611089662784508479924143706493274014358752342622620508464173298446769758692384432449446173391534279767595600999527625916573615500641201186900413095223376250778154523565910369351799647744808543140297841412103957265401937029160810891036080859115488559366649997329103701983753559188602723701424394773168712543754971785705006126774213567501086359861909263875354537423375622477441505968740119682121472985438442578883897840340617588735282467561393954391539308163712103739494910351532704754786761250757641227305818645424219283622067185129060718138186858507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1449 : Link [11597] d1450 d1449 :=
  link_of_trace tr1449 (by decide +kernel)
private def tr1450 : List (ℕ × ℕ × ℕ) := [(353,d1450,848344185593980617498120800101854610877185768003666040009277490761512267073914431626239330069997682112932252067311776731859983467556587581023717466268042706837700751212980994820982296490602474095712695057118642099075610566290437398410571309136733646491242177859463544944469418861899999397006572899634615435044891565505196443325535990404116855280710281829330383868064226023647852041283711554206699192925657560040333839148327234314067515583675239789293892738364366226067307039605248033167019685657417771998277226894057509883146873817085729617411760423513197985856991262989591652133450956776120027891163640412156396699369874296287138241173428233398058842632080158743041770422357386012083676149404244492261776518281921533071275909309228062698318891268290147780135287156108719982981636968876342307321482306709435932273801834941668125996592239350098206940940174031936234263897238789963308009023365273093078493273921011017493515370502568743174411147191191689308136685300251432121003816662709790321694802503380181402642776693992568819295981059960223953784280063569957460065713146913169293986110171835360852008254066267411544699927285449405563261183295382726458806898109714594055681424606643285736070470109515307792763868023326125014351651146367985009017466491717973226643460148989399495063263913824408875087950829997501198909327879432542625056751989859838593066199261156576085980932281777768427099937368383678232889557997218189545668609942558578735405465007738883246814663903704386098528373295873616276361391105643770556418386507992519937758111730890459848095171465327636319236952734880354370342480048481085744845340486899175382048168676583821062496096051587633547529009109611393202018641863850926642692107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1450 : Link [11617] d1451 d1450 :=
  link_of_trace tr1450 (by decide +kernel)
private def tr1451 : List (ℕ × ℕ × ℕ) := [(369,d1451,102603869829495910608660811230576313487407963615218777499828957130850926089261876561047459645819876536686699242566157446176720988622788969887628087521575409756524718447420052711921931892099745703456242945035652064356006806604462686940460964613078412810491279613424868670696121922484095229783063523970408481533697227178493415840898798660998040539547981236198187469101154699639633663777962791214575203394612268850066846277081548324725131150331926297490758968532461896854594397178963654605264035303205034787516561172491747072545287085013449891594107552635574409447995963399806341304901081038651517975760335284167862556023163107322528078148684573541587485771342541718102843081508174365060630729485470619289625646720455810685551736354278328508759791339237544027001431129524405403944953404384500786875490208354678717590318098905895825014589084550187380130846142995378678500538852583033922436357292139496643430177660285990139869619355471347146174015230303483819107112435855526628104442304271299181900023435343634047163445819283161287750216532023263939360133129778368695759224485754470679880659953624371425332488299756715239163212709069888759234230138022044008173996787474768022858262048702380528333131801644793158574952118713913714941705088292144426236339597471311723318127263094913562631371174368898886622270365327806039045335405761809661817671128331512128825218409821619979530195786256876335376229732558321528767417770549342048545787746606186378072332405631096477719877621720537047917337882874719097195852596938393510434623957378131796346106924611851774294149824008438840930280441356275299506175317875731047524405640898813282133719538016034284909184657732106003235658807369977690688875040124555967730447075240089654075309628783739698352995989000565288703629809198240927845441404928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1451 : Link [11621] d1452 d1451 :=
  link_of_trace tr1451 (by decide +kernel)
private def tr1452 : List (ℕ × ℕ × ℕ) := [(388,d1452,3344119457775037817077311881149542966434893368294052551297582375288243281579956694015130863473672313838511133561496336871228146141734116406440731346944952802758452418793994938732812461868693944753571969105793248288249172522526665576158004579989697006328274612566078171370264354565615637013127683830443095016572660116383386343629342850927447575614237875826205718177707192300455560896996871626136100473713962923852670897710215005517917361234487646190453975939450805541002154727414864978360621618460062880836894556683003431383801381393426987334496504874453829616724580010883864959412208399361404504898750151719206344267976674008394322254182146553318743454580202859870372556141825817077421310618350479030840216972160993691409898348566556544701526156791902525053056944964530623448574268990736483794613107499976268064504321717338123655527540330796827327322172461115384751678936786982674128837358498863032632103458895062512443496361076841012350681162829300688652301566278788464588925055510632247539972870596569963391723337230076924265522405641855004556201873862221764819368758485912400661445740774989192555074591885342741222759810055540626044990672532253385865265140744546508624677811089867495162551258280949954385814230455690031538614746219921092410381426606231898865194529924119718633271071481336145017271612348705601722103699389044644583607103071151714829890136362989364805308138948082913497920347100501576890558284473396670503991031929253300831508533133251322778995649970537715095820417195880661480336402198696505808809205754463487295343859258686922848772285354902823741203908121749206326243086744353676204974374935456855344100866585379606560725703356323933682169897280577458023017795910328347794447014829765451355845113179566551461612080061014314200655166639185521890947783952849786437228395409828598365211118296848715014491131628040315067903597910566092950887637385226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1452 : Link [11633] d1453 d1452 :=
  link_of_trace tr1452 (by decide +kernel)
private def tr1453 : List (ℕ × ℕ × ℕ) := [(410,d1453,33380823251495044476515339887774677035606359044892257629314807752343056968900510940729302983426864475947233337288618309540615498952209282170186250666497220794869931627528281503640350834573111720974353874279541922984928085905662364097661234010521329082683878765123758882082236487394135121113957336133213022446312245937721553419773054406630983087285636519527220065502158731940448702648099048951584913298933364471351899537634687269379694949081626085975791956548217694603703788516116822283137581869263633839130606691759794198550294143981471838247910613233625884907501518226084543808971160825213326718827292480590557743039487330975804017926518302989750233530410365260318060594155536756682048982975398551611852002561683228611725556108693535915247012531526618137852115570205275107747045049511604174241912685987192509721739752220277653594763277522138272748261458325511905974212729802001113930823166006291509877979197464367631635106436525872824906001037419777898274858486564634507133911882171884261203936878208376383687092094632991485746288717770770662599280974133681564859569125170796362995565740563505017759326483369151192975177999820414844273158710810382315378131600920990869722178268951797752284830372391438027666169482159990438095160364927760195585355897046167849735782647029092884898490824842604425227658869961366223208308293518454989120635046273996491244355328870624515775121215174496487859653632457603377338146937829326092696735351069240122594697952779823966144360828876991973616472846197129120502268767896836908844412335731495045747719936631800078098489540987511157723655583617719846221313537539894823597393281462866781787473789728746505170912119480767553654713536228725940726949948974811633827895219881362992307604750720269994754933687173310601071732859031482353186423481322043578305249803858669705556066719215362725996261039721181448014058501143427640976358196247605836689915840836969276685750732934999639576946861346673155854110573780131147536747671979280682881867513858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1453 : Link [11657] d1454 d1453 :=
  link_of_trace tr1453 (by decide +kernel)
private def tr1454 : List (ℕ × ℕ × ℕ) := [(430,d1454,76141276989519187778363909797256386194086169798273312883246307033528601053547561275004683708332944257318319842395789708690516130212711662805133698364287547502082202872541572621187910819861271921953176616553932368508473241716245669591323943678489733812559225908335132170799526904353855540882187295004509802417047093534841977275197843216747286460024886942899231694567735176175172684774994160344160802985475881076078358646616080678973046808574897824534577185043936986520801436918799449385174783513086627252667373318023178721026593970844183798931184715098750259501345182838122146214902789130307488657324263069193327713687242429539830442040899975726980993416913174761245499261152584179736003712227334662028733575750891760893145414474740192525855447301690128586287560395488329892759987607796109239825529836113317574002720992841849619774060377135223477494910866117733472597269049113143729067769360428744184508302866982577527345869401474123663650030789617141353123554042280358077153882820195881863981890433036032454050922633045926920451287728770544637844879048637972178288172559445624294972809280507602955001078175181481317011126250018809659301704664215873949854170293352226218516430997825679814500509637092970400292634268750557166495954820986238365153475303585792329304421041820303634112714478094015888154793962257632183761481116624118042105704031038890374942766120522580817792449660264603846749042617107539768290858017940551784693205651974004551546956758398758476826518521089381439020075456240617331692946208197333347701186739777708971663034286097886364625156182263229493584684748949229442347793201939475371580338776634053532497742215496252487704652062977794755886812764780713245655245258183721019395875573586066759678332477161330539581193471229382318638836945818232003280299802438465962601226834578671840835682814701888349304675521244017696537366035383420212733090103417858772928041078004786639453779655966002154013785780021805031648437051715042636434320766974270145356575049111050047360303866089694376772840570423349732067503917968774024262916797822935139663075063248650240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1454 : Link [11677] d1455 d1454 :=
  link_of_trace tr1454 (by decide +kernel)
private def tr1455 : List (ℕ × ℕ × ℕ) := [(450,d1455,170589679649090649602862379800714875008896449359383062535597458602822514140719213227264060101521648230999922741016486640978695073128019792391305919162226026114001055827284087960760026716404871535030968856549993742898662634304101368785433131690068136881099680632512379812373077269209419235119034352668486492152487384489076364714655268508758973516997133690417768391887192761354629439827214935827505581272620325585784998937548435241404003904214519240688610132838232809569632091369787704671162175223959084795107131332262623790976692428268492265964002763549481553092342643435548669995559375921766504373189548062309590095783371181574715542302252820053311630748186315411776319879583480427591372420592312412279067645569386475536172076017027681897368814279352901175941108034115090729475206550062762315427418388377474720673395558000619173750974437132962391127674543537513755846611765427447112413349316648701315307014225516722678300905445496110332429941015406420496045878957791953893065827328839215216563268096158180455099496156078247254827181874499479926323031505243099725287583951729664629023398671708256624120654458210185647840556530059125422933027027231529655893399794259860497151660891779178429150643837888483055715388514606002617051177627331522332727463678695881878568251537275594984668888197138900648149303913963122492799271581393729905530600550742068614433639180835822023372445173591166790896460012647553024428220166932156524140404078845341222369687579057898121805157602888996284551869311342337085591912572342310750108598249259493133005705579251510474282013409127893117928278529134088407763289634937728944428068532133116520105130589595726510299449447228793910588840579865023057091282805865325577179225094303163031503923615985449675224791774229433708186299425600870830335087325161229284762483874884346644650933074568577049912712740718068476092387550685145995989090202796437727824704250139061777649394085568104590836263916555152525622732468039544971086400492099349816460188630725165270130587869390178737554922875520947904630815739118960357502129313753502608863337157174160761082803387708522870480418071498390385861524007570312996367233751578603674690305489563366253920260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1455 : Link [11681] d1456 d1455 :=
  link_of_trace tr1455 (by decide +kernel)
private def tr1456 : List (ℕ × ℕ × ℕ) := [(478,d1456,129771655761156621880163333970305764053996279069457713801458046841276246800972517603195191322306831313564705907440098725817262461171940914765176964704022646910571752189052139166933678460303299570325464514397595201276977579703803102115641512791579485895751438263527063426480631229624762704921140178441344757778488353223026333023849245199140090721753322384961280594565447915505084711962663489005790304001982354547013283339396143704097580121905402898047023664334545242201513127442760500853995644064912195920567091756808512761583015405818297383046027327645340175147458663798544560632899205079372057451734044172460784853019250821433991984160803603514825401968017599790799033069100217378682215617927777824114940748703603014199779828687246035017324073854696983897769604300923591652135974842521995319946579086565777336058425579733856517273503352292370751206589660197562825785826313148099263899487477126297950995186911158345133144882686865247845636212617291114638858975644644178989483463558432419474569558045534389035367023917269593240343037871348019816463026260565069998371634072059498150253520579853398704044140634752684288106786085307259728641099535387475544253389738347949668282413923033285624086524973530432696441290556548902249054394783816505175450832238508489690886438929869962106439448519604996502397951284568533337861384153796707061878541753101259366993804893300356854536285238274848761997927392327974718939048618644613627518653696551584953605445231764523222362752946594203247684008121252459585947653716290870013156907332739368762556976852515516518995762432528488526481507702661854458072001241694335647744371166551151182584121705384962796462890378503037693964873297433207091775023703955692146371063247212074173101633674095329004656637107668174737032279851504802642077931850271668412549266506480169413832207485264564441707275433046472110851271266240913971642053647480326446050624906364164601856202737141321240444870485069857241316897030517724633403385160654634733932420682041130953418456744628439297338341746320949231905086402250075611295748956430666201327119706499884514431197993789110378139465793771097235300465679050255205682302509531017173497282294985964987509968935681469672405341224680480527363171199174628652460935059721132543727366870104311286698866782138312188111883973989523451762819610312711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1456 : Link [11689] d1457 d1456 :=
  link_of_trace tr1456 (by decide +kernel)
private def tr1457 : List (ℕ × ℕ × ℕ) := [(501,d1457,82540211283615863647032371517944138688765443586085258665861679556959935737034924242835900131790851324525842443580190690742921544418763015461246384610647720481598674855393943956657040905506977569153517057041203797832897085344801155987575025673289660040531769752014786317368741691744508921014209254934123669787548905238910588289215057864229753457347321121008872929959466159395687989475323526533447011525206720551868584861317270132111616844693398680223342153293853893964970463766985546140418827556759644289718224352148422749871604503814468568005030052153657243290759304819766012957182639913168398966063571834311475394144149531983747980341734608256824647023673426884688974020499947635322457104117431850309111598301774432025832554815462933050128545834607561059917455337579232052099306490068515353104630962040170039205346075959680042398915533769781236534834187433608332590344900456264652763531933112547664704359061607957493730661634890098601693705023282382307884326584447507985456495300840807922968380613968865496097043436403807248238959260175538253789330313620807638405587448937594204270181672627086136010011087794625225206986545132012683902402142350809432340574263657950761027415010265765457520611669266017313642211194843798146846161041264433653306595010780970719725250806644886627447224026018846701665549372132576944631885638274011589623687957725533900746268545364940317974178374143658238910245675605628590663022758296230091977607404988808642144225500562727642071811192832607263893753086744958317715869587777733682644674147158117726433301608430260659587363419913887317921684996352464260746220651983290334108152225728113003742673153180955231862249951742056871936583034551462413620113284696900324130395220361691039412676800338609770920257219435889074126329624756810702284767613044960922147993057318053505891424740648816959895504007973291051257496928833256631533731325492883349409547634785287812835207319907477792250102736316371111716998896808414910534816556852262226395507961809651816152751236860641890828156593220276718616757716071552592976885213499972604176790922640534562580453820007479480913419389058181374058893502137552016399363980391407864510101541867170113864171570602243401826028394234027883419253746685436690346006231673028184701632688237848976268900835260722828354442833106421863182163457264027367097855239164106576854819122182505473877030734891621110821982232069317625726190197665908409783085636105011200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1457 : Link [11699] d1458 d1457 :=
  link_of_trace tr1457 (by decide +kernel)
private def tr1458 : List (ℕ × ℕ × ℕ) := [(521,d1458,185212848081380463801068420882750239961538718105192137549527591055155954120854451130500977273133949247490751558486467230476988506966573218706804718244858115517266977871394819978552409327344930653737572340792047182894536119172226213466416527822921779160707682287444137909146659447136199053822378889258944173579631443675270020292812760445997305969945014939260190833906625589071803651894532743180384939191068787362721009284495637492843043494966774574573272944326111793022801043787907674555331412092795110656380403973499346433113350910197702890063269721493738661093243701213864780192844127663655978807058180348357391108218684135183267437623938203380296500926084397052834327583153250687945245647999773431370269836273249918193952507201759132523690949448097933860503960853875609785490353637180325790422504743531302642635035250931220341818664066639122461433828782706498310215829334767610825880396523027559443975696698236616677812061404162786014357880804413079582334748592193907092892117851551499631049958840562951093489802025494257504676521665980037659462261767287057543091222872674589113467230421752829386784378181236199685226548387721056516779038361531990906646923336691426186783006991476308458310310107589282602961735297463863127593926547027238776510068611369394646436375667826811705905398071725364144098371099502725527896058977095371244134327884112711247565419041212626231304793156101759396987354898669933504475712020297667877383250406683823767346226758331827611205370314752837508554798159210420073836279410400665946190767247375995194412172916770136704756656058221229393315505063801489436933033806890024903423381311067960085743561948336252388490301637667717642433215831799124073038306555342107458383990783004472744400689868171108236383805417334248312839550412474694774724648076751866435182593960486516692946915328817672514471369410419075597190236216345218976909709912307235091371633629710207453917905742599648429487702500723109591559171707897678823280129031598294912425249449631682704507149557651615177533939385818095103696023142469156513265623341938900845047660486207279249344120749621672852164319567404301426467020036359752368405876254923112904379379444514182868828583066441921385642398120028931874553565661256599487363900926150080100453025821614746867319573053865848360557157810422205284443905283554164910490445901237459540150233065649458158477389918741870920100053981869837301136542382157265915261303525450595880975726620683851924636720238812030822275762714343476005530323577029574360362575310557842562351109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1458 : Link [11701] d1459 d1458 :=
  link_of_trace tr1458 (by decide +kernel)
private def tr1459 : List (ℕ × ℕ × ℕ) := [(552,d1459,38727427944786013556611850744216203343108279214526826357391623771499637986050604327216661835057036654691933991456309987258518443681818752746700838991694192508141508655311332833491742018013630380128831623254365446749908330960429869862553451104494201610411852332153940050610431251903260836498955761446958646601818578881632194893823771938490904188758707601564771623864990088243736490452845524858096279040919638487518369901469359901961395694588033386231684947326275348823675321992078801519060950881042995533473222806565177369013503120909115589081718689315906137482024620991063568320273674361249107064989882797228910555635500490938825485389717420701322827069120064709439125901925231556281164714759643384280507561634721197566793864676155883527590090344964237740286938762421005936383494819884169395891778696987663257236304455531981134166517697432583742390707524371631125299967744360562476535663352535781870996602647433170397822018354657602179976681066284997325748881175757676395052809215426002991339268291876441790261201550519257042351171145973366950772349895675612556799786873503855854667583685381260103426826964062609415567690660892550741725136354839250048929639826452764559420421774228743077759468858303088744871379634618659864305662428810743486689926086747632851056973177675683743469960266372990179397481032568834063024891479443402866411729593438619386635056088988149302450537012678803963125797396537513217426517899355820207182442741194063735728784808602292068671511635853868054875178050090451866410364305328607762521720348681498561491825399134271331520297044211662395734841744740898213533220464755435818394216576831773725078125986223781333266995288804724691152624373079502261469072910723020647124651143618526212124964058058863383862300564030712754795845800492451602388794211558158954238469870630023927117076324178091321956617179294787044968600253603582220219845473753419974587645671481205689854131086765872408259337206543333610894825567247238753973245743879541496286651942189737968861730836085399423208454342935452316017500764074934223830073672901115741208232885407483397381568700689184713864566019201459487530448657674441297786252625874220144501060184147435413746208787167368573038054123699189390123357724054291573353956755933272095699115625116957836919885798057283644524700533738040887267662614360234094728907318246241073112197959201536284229110886717678700552931863999832238698210841714180427484649336421891342814479180675230168267356549581556206741683500026016861683385445354458816203105860778970530674941504214005920470170062913441741825507682642018849105351372031324808696124026849550744964189051101588531513341715642245468965138378993805857217602191360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1459 : Link [11717] d1460 d1459 :=
  link_of_trace tr1459 (by decide +kernel)
private def tr1460 : List (ℕ × ℕ × ℕ) := [(571,d1460,1363699462084685627540954248335973065476521111537732510385997472861459738387601555548242573608498138361403077164650452590148558368038680684769610276343200145925981492305367200389825329988375412091990418653645100317688520422630851450795319456841424677781035147519758989294214312366326037100924634647289294162361199468591528192266154739417141748447892757996612735126925229919501331267872719899560886082089081487641705247311010689746758299350391403457255447985124114514125224859105521433867644695107441257186690113970146366513447184578557227691060854259035877195478306637133427915159616298192326016428333875633959753696253591943854952229379218751085982881563246483287665269106900601581978464383901804449714328056737528761452251306818249510902983642223401709116941747248821517258171946568334528791357693369569949373814030144850936552030666127414400428464043435956688917904151265726091688420083354352408620963261582996804996434712284256105868149031507244032020555805117472505142413651958976897876554869435536591222616977031931743937914504239687466163444012702329005417291398305655029948167005675855524323315167763964477729714212733261531571877423381372658989520017597695809429562548745467992529852079209006466926565655918346112761857625064974760760036957867394821710768104810227177795454853312520052244501090667320536840392711852571853413345136667546497488253544888069932686722630700033028693990658797893167729831644651777449852893216201874726471265088145859196762427421642996467060283217322147585724396227742787528097028666508927983097369782404039985559594138608502383296464224416621505581416712356222670080319209653143726135447606902678453855213077801735109838123403222013382064992089382086335631034198157847239601910363194946195834178297705176533519132089803558504687743575267369351264797904305544385394769874818009050189605036818274081101349078978186100514295314306248664996073465508260491977337483600571333716537631648574753736673693516956255836421143512963401128786984885900106836641134300405420694010141200690477981876652928797785068493259529847656810655289403454423348895563162783162007598841046234230080410047799756655933978365992896027519295496690819271960769479964676259685709438864838622055761855986166302233494244237575798856086100404380969151378668591609894797722348723932072913005755657900156556892363614493584293318267042952975349127525729109667952644188142179469776736619496609761639264155987997812066661735939634537855742982205519945163676379490285634319106799840477836965591605564170878665259738285896309140963444579421856081779258675007898752332260016921897017132571239866546222005283026509583013007238781908104406914694546357161280445759381632250618872113926356113094265863240102890853360137777041566074934231166631801955627080876033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1460 : Link [11719] d1461 d1460 :=
  link_of_trace tr1460 (by decide +kernel)
private def tr1461 : List (ℕ × ℕ × ℕ) := [(592,d1461,197478795448100747970190199932318509918716273880021585492540807427814061543800162821587684973976058123044563524421681958346500975598637576605775950983219759140499857027126881291654501695287205097595797176652789900838291404596892131606022655033424880262687161378485190992107251386134454066445472009587545129384031606908970816493343039580588601720440187902009616008918720539744135420927877805051759369091885455210665817797432290092772565959698542975876014810788281155840233069608625545515855739477673008349693627332891550228486312133395591290069419176209711120572853045400349389150875479590792971343260628329779745520330218324888415489859018393284380330967635322991296950993292701677441974580043515790248860327108771468461043953452889868425509551463703773521870689202890780598737176739042638220241972555848712082983082136099503876210416943461056747712017630789757108342858992781388438325258011677336661975669274936489256497680717121894536718382815955748974214079042283419981135131969352260206090221469902465766871018456909420920504398258436914226920498023372537086572450537123015264312290296442083324650370369039867921311380644174224921490151594498055772823642728906147331227581012886901155009995722931346763029574001503695232447008833241243268445153612923139135236515771071481599712461244776600006484277056878293700514721196179104958993227817684793381389164449859175517903946853398441295992040266474818164458186766417644038685075620006756822387449615117711433998060285154614350956984924435334527213934435224692310631730366384949379131694158715205567457018873950397640353391656986247182841036222585146553100341047480229056885023188651591561698194598746267937616643930232161583793796427057328204218858494257131618673355983427286016828560684613680487421691322903767561985293931306791790550272108666190046641036029820599969977546799949890740578800628928252599476604786909300563362946718947359638165457084584077272838199186407078963345882224797919598316263675606501390522096112684815779762532706085238311754299336061092611246410308876775549433021874722350352906812766011417528812444697388841762883871144300916574808261404431716539501969215926222700091358533977717099636690493746309770671064238914984223514085833783808293498452362316407174539036555473632414914921572390182066491980984486754916693948707920304160700205356791586525422378685386258352636912407604815234960369412382064424700666087000764320511677969167901615249513593933245364866367250747598928573437179241933696075831234965196639039432839506112440687796168500910403646412156624940034470949702977029426669652502859061428429142264177537605624035417323657005561307865057764225316992558916146284332172417463032006319970459031527065342056403803901579290416695544664519878504230169712060927903997628631013718293188828192482347756984240399689978213979084756413268486017894173316338809650161579652349961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1461 : Link [11731] d1462 d1461 :=
  link_of_trace tr1461 (by decide +kernel)
private def tr1462 : List (ℕ × ℕ × ℕ) := [(615,d1462,120187694320251417646589257666898870834250906814367078197764224573405073223425075918796718726472537196301952075655158647448596679501319984511047648054056180394597120626587335532631106465903010986355094779347937926365591575644533641960447860998508242508680093104581579067140884415982245404715015984866730729988610274729845332716592805728846444457054987363483452855402555478580784618400963466146457631276996095994580551754009465182208453828369295553378005609635063590685717972355802022060589146622904294078776649843376296865642822574262939094958796365923723286252820836691861749221916196286012103046133944229861325819624406396423978237740238830083101035263973772632964942169691009793690695609081618915797970731600580581021824086332948527840164088637018399388697580102951757054504018612476051073069708361666215397703825965925275801204899025419162969327035302499869414102192159001067752137261312317149970854373912903734136685935734591658380379987023627138632572141544863312858351167867882267408014237795653941450915586725081574066175805712897199578973087049906786245540088722132298184459352629102162250852405018972996486358025890859535795696916404587399008681192791663515586206056025910645808503386877094504300040330522692271984686444544499249673260832179145563815233632477494161825481390032019450498165433251423141574691628560670791338895255023545724210480109726069334846293708900597779671994185991162678672747096509399466674444392711236300470176353290181301707489609560088853486040681020489249171439403743414349666244890163372628161056812713064031591787203496896879570666158057567152150554399464191789101402460311949808487307414303533128755254424346562688453282069964721278633979629495204893274121755083185830112494785767531920401962403129282790097059588658840493622891231940807787370465156372980817341831896442609484225038686632608758835613244161733750234179828840481998213736830421108469317715040037681457144094828012100223663928654699238536945873578408823176211738657264951939350331747875013432693127489096104713882856078846192724665846191474536105463614551868805109920090870663497489050346380439274075174541773817917639019275148808413642509453383827377329285490058983996958228563947650161589914231427949690828791302364626673139688736135635714041486068592076910775488797062696186636973229539904582445326336064126593485636690498064691753516655087595871176283480272314401474686503221098419069074262896377566704413742626698819875855062524337408251392379470211324109652610605871884486703868264075906728538171750015812045002205106625254227044650378289337270418005962633776540047464650598939125270823231343853040995583887693480877980896245482254077188534310799606047314944584212875779307104148169325749725094802053631838118375304280006576852080548259487449342595197746573091984143656217666086575786727920184878504867944810080063596117172076195073857443131503146599145893937783315233512306988823951096367014610045818715063943945030449901099055856619246953658640891913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1462 : Link [11743] d1463 d1462 :=
  link_of_trace tr1462 (by decide +kernel)
private def tr1463 : List (ℕ × ℕ × ℕ) := [(672,d1463,4327045683604470722430056406234575944072409287674952220980114986867564990930108896678204923282952216717219374414462814025152636370963767847176650149123650700086559238692844625264574404132302794328764711372440553637914936187904983273632670274679013110474517914232522892207176206315440084203918342101975053232354933516524106624892939492094645045838397853487726907911906139554891561632021376063252824794049476991127671323497465140712456283852691694510426513361291973312874553774161473648762562359474882496631972609241937622906167923719269944927114701908946182749827578432321068986581848983697760893944022341255116316684299385693446103111312970692414826976345751730137638478933543029527802546451493676019096641156786926983643249175194830096546822360400784680914275769246146462402082506163841115151885837135444319027328780525641161336008398505411092718024793732220300618927278068941677769926395415194532842845661338422001062738094241543636366979991168455432163825909693797820302708304504172908523465177718719711858269778758657737698433191462138790563804727098081829290713773379172171152491388619288952931184806540765132872891238060337766452067133621687093130996932233845861177384398865424848550743906047800846857512006774631876622466846524531171413005309534822822777991884266806523964420652956077702568852005837442620343558767010741961596523073986289688695221775438729330910257284606308193369594703666797924165932875474392283475679455098534697454852715904730053251488814942170638062298218297816017224527321311328491368075312801605481809370799520578562555669076127574879969873243832998386319716656000583727946675981775402022122267708471314166407842328874574364714226302166908877886061203362641804897692092233728942523903371994674201974699675130564376860211265060599784346783769967742586599998818520373643102655237875067404437890023967822965190215291330430142941205288031792446953878595470333624788678944352358950764720896851210998935542645634467699844300473544931728290733787261706242362810958567215752081984528750225667181690002680797977675749424989861375562841772555056247270272484618697105421943003055930730464290597588180146677646400455104471674659445856774837156224704059653966661004708156841917389246355689299826652969759957138530882946487283449533736142012233025991421483276757983120020302385551788126127992147861181623416349482729727414955554669624238888917899513682968251116353892720643483501067430685377566034678955877145686301121195678128687609916543071352539144212643266834199522919194307321651077799482074267651403454327470337501267891421997097478861425253273255307983809347812049776016221210025087139481596378602344164522688212275981445906730415470470796414653842594629778885377465049991050290473897433672986830081468784133926785919593829705195542414356298514921138027240584530412206037850414208205588371645770209894315190743165710708368791121392971547464823871766560141454774319837904914128055729649632308437250786949506176975601113154808985270644290266502983276671413944412199554906135579764262134787759053667644911915438033186235396525099122082315413249177612937931311744104451502986263866139100073719484294857720315322812798025373173505310758352262491614356937381983835773514013124097022559533740638685563831383455463309330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1463 : Link [11777] d1464 d1463 :=
  link_of_trace tr1463 (by decide +kernel)
private def tr1464 : List (ℕ × ℕ × ℕ) := [(711,d1464,336883608214755819127731899962079066732539552945034580641562234472874426998217990656973194190060656323055156594958296401041682453142968688734285379661592102758347628568056237515816519006441294420113004034819483301822599278041966708208328591179652719949036201156053208258554872981077527369469365808134350669872224099571327109928649342166316485431105014347562141003123092615536503718080470126194691960090817020519615506375764833553874666354071222499000260925636696000114737582278837951019166533415732170139486596032535003499642648466371985272335463180568672007524875663996691188250364051719865264478811240147738646978964913310676924086910432274483825274223621337885885004305937918553074248435146681700810879556590849497253069572499139516326172212724552562494791661482495254351622309698315428796739496342560003874828617073287745226294839588325721504484485959248753236822314223554635397352412526189711275849164722421453845835179356928447218740625582530532405655494821124122890779311181014183403259391254092454406746062843264238223422069684589695850852212016528745375213680652455487047415703914216672491055722088830589893345480604577321834578166947903392169449359393483530832039702387988894692029125500783093566272496913719564608480443996713044639303692797039690452681200295706573097113048068495623424042002166083023613909695522533334097975055468937867359533617435317511702736600966352940637307245573152372098096909072207230191065859160462053893502156817318642123769746580413740074781353101870403316841627603722014519862696820256826932661089928616492020786359252454725867359206321607842318289971060492812338311771110887438038862988164415466483715952491619664603866254121151544432178318219405483770172320518878378067357211761930138347247143547896742840552218671330582768748627358401363600877028640167309867222079613043652279922180644797081073736580573808716232143198522245287465808411292772814043557264640486186517055413159952785108093060291576181592267215532027669330348875368453658448045526933778369521662650940231602733136464150244835991826764830213328372590797440834064505226704318850838013928227960271382098900847285533911268073813615337858622413534906904679297114626106187469981386865490459330224420330507625913219149749907219954403321752868936459392006164844226358074523269174440531296508462891238676291486158813146579255064576662160397477519732159106080024728430636186430703951936163979892444166393529200892050284410584285970865124867129101386144089617278313499918262102318521908294050877364959835802293978524696502172627838716417040919765970269740567592756654152818640584904274754479084760543311536314380422400028557911278962248384883214301509924427535455184804438042296460522210306782540173006963418922567182067158785797564476006597005938014396863471695038817838717696308249883510064068214721427495998310497254885110686692225968971930364763970351401526292480754521905793255012344593719119236380010532261982596439734873471784651209047285867018087241434231422433470335304107995072596508180480926096537388031247247784670184433437544864559451312159355414108181575643065650075622114672983533647442605469248442321607789683401840848044000209706710110142741384031743090470795478845085218347618893271459616753115440384812612766881478476375058483852450080562646054602067701697790233605246556430667405872908909277273238896952793838664306168861995317549392723362007875526437934106117111010566574567392831747747735605457141269069836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1464 : Link [11779] d1465 d1464 :=
  link_of_trace tr1464 (by decide +kernel)
private def tr1465 : List (ℕ × ℕ × ℕ) := [(770,d1465,53006803544345427336340574157937890034327627032745050690894670208716218190811766490617561643171916269486669349779551295526453075032421837075685409949696587658014209539830454823041674630032627698923044406406700922974588326184084870669137571959592774308599559423339539785489053701495824316751342906491766281682564635507313222249125906839258077099473787581214292694729843906571516290434730130629831615675229766245634499870398507347984624669192923479779048338049696770676305972294301730722491494053832707082739077669965048916606178247330892944467773159143339659346503513966544746035923839456071669406946867187859357663564269429140152408629171419145109775656590887265604370927806896693462576450964904302069955029649455260364509765134147631311207389794341403192909387396691205408948134814097202782279450009350908559922240248689159279474720063358229847638137824540068594024234131531226585702298683869139946720287788651815226855658655143758094187119674864393476739670721449398983828578356920646698490857889507025362568067273019993251178361970140861774003468229474252692558443604229087815784823443502707443950780520849976706553563092881129159185626591588501648327027296002131760480886016108517379340531907954050596395586646232456998906122703069126627836270211768058205116015245780973873418365943420916061670068954453452434541340930294664784205629263086198259946190035670453606707268785777977248127176066813819268856536771581785774134675322745995464488826979171075240211508016361239426150466487606729629589885972882509364685022965764474316032564818055933078785675900336840440005787256842154210928273574840962081589674427174584818494715440431421262140656105166987749889212447264340035437893382427050436654615468074743617882339227119482621193453777107292030656452833068446723663906814453975254452378654326860192903221425737577804193235044256803941466755063863350910721475247851293723302740271885772262586682489971808849325857719099593624584952774941889317196860385981741723639704053949527732405499986938564756994078926353638557754045978121973645603731627596130745425016450517711235793865958180377271331853619307859043368985757148112015535007715637993269570086204009399539063682676618867723890797108038228308131117026545658152810049261607463278488758713771561053035168345750878811318784286079415411482677116300265178554139475476775977875657917963107893157655354604182133913772234681033930063332320267290452303331309712588786459357639706653339690756696635261314145172175077157168495696403258974460787975131258459458004285039076908332360840766211171357148793173260117710235221640522697365048605085657205065176639635289150025314249652291864496976171124037481305057409969997694289324182269213836394951140168051723575056808351050465309862519486838695964903524672826081046813244220881678671837131126023103983393559150260349991129136487482351567390141135474082461446881254800837505831095504990763099114625518547242886635778969959711592105058365357465243291726887462260220675875686409656322925029757969849540727244062449310322321424461391975965606216475746140052879183150822211372994513880500713253494394457684718569988673167836543617885330045693069504802632181130526670763141740333678963677730685337478379785847444426957562132119383401227725810678188602898629661279721738527945060743192756526129850987297752039093573069390166642099232666653476530235820548009409058078082042937092432988288646641097710655195355497502381025987083048720985770631615339725419668296252683700113234057099211514661189473348636818664344929446201709140129039233556787224552783103160452736460048219363313286437158450616523821057928103274045198312451134011490064731238502279458050426008662979614732617326051771786161435469523936645784341326464602787282945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1465 : Link [11783] d1466 d1465 :=
  link_of_trace tr1465 (by decide +kernel)
private def tr1466 : List (ℕ × ℕ × ℕ) := [(809,d1466,3986446610184703351446147277419774148305722374349256082778919967062912529722605439006771501640961039150895885307993116458031827064233694616948001791400239408087878182643223453345504214042226975189667864920843169649562545338987794465923009285943908949660310866501167779909135881195090509560491183369070066484024213523494526685873863547019332592667340457834205496481463798574791450063988142193132228054648455130573853852154108623088906666702957446243940177057920891589826977175019615146852557328675042349081746054911838539915850859243997943605975620679966506598000210692837840362113308373507326737346489041088956283818958699184862681095013049564531941079144424018088919909253742727953484775114069820687440332647263035399307430164300308142029995988808505517060018680150678004813080478589410119306504501514412881419005552624426141262852317293071338517951080440667026527700615473265168065236154999961037210077091021216354036094216201644571017010530114313911293412907796955097631516543604621981501675410643657840260312157006108844768175193168588689276130440824863356936557897443842730431118057670569161569617348596053282253250042745294890383794385256870501581321519302094580276606254663437936054995840850004024551822224197884735339511230229062463335441440936057571794757749145910383054949747052712615897310142671828238272184855265219762736816297604197739368455024023807068535597999015304600583873137356030596321089251264198391448938646074829958864645452172036929660939342084268813756700045315201755559545532808257462854867507348557270816719435839292318167268168090776695561840402705659134859234821490796245369838678683058080688382205952285448603837305725804920097064937085804018082070437382482559597872651581979001259058231434743984534680109854081798296617282895700560654419163350403587001068959161750275259590124293746549035706945108184156860608531226709525552892437401450542087285187391239185215280251536944061677825374441676403646084427689892318480160523792180219134579898051910427593306289752042905629006878993097251044441102961558169844560161162369302907239595645111879768935912070857806891851895938094514141181440360626109670929738741671788549164682181100601038909938241017113385253406651676967336070728795791242516802188834333868373063840578604371391656020177098976664507946949933217934496466858716964055697423139734688536103749844755676740470543104335807036810171773808311391503971036395829285377194286096281918067412503959722805215859873098603987980380319800888209746710951565004810948252388468207757928674109185595264536313642204786726334074848275928729727603702081817905892895854741160717726695998211523703104220416127059673760989483571820907282528061688762446166585976191986792802363467520862863791297233094262664672247715941982906329039188683019151323874498840721310211857545047026648582719687047334685423636080216284953391020461464704472435657773838135999365988646731155608399489501818784776957123416833512546855292462590466018643795222231361038920739651771258126117785320256341550058305301425320414188264429779864299359387299162681589201239033596153611184781377146280302833608939916031824222599016956095111521938741490388271997778432959678777729763285552475887174255754962515304441730755644258461139649115016028071082786136849699570821160326581376436162743232188519538674699684112841933996845275671763811468978633600794268421107367902615367883626273364237733684130180429319996022420873787429368276862686530591298372018501527872176239983341368157461466559296879079076385696126148198597844381677508997015066393266313868912881333188804483577814745425285743006829682687270568365488336193533836712217466633310894161055426135563847994817383917879809401978547182965222731460860003242689073591641682007012134453315976637162987129171648679362387398384000319238977588469990198834689116346721469855969854416146013028821501629338121089587582808553752159992224596154198724234983987800427706043662348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1466 : Link [11789] d1467 d1466 :=
  link_of_trace tr1466 (by decide +kernel)
private def tr1467 : List (ℕ × ℕ × ℕ) := [(883,d1467,1103358867057920057917762611362691707059298865051965067617323344128769945332803365345299968638093886453718853406944031602533475620546632907171714002496255463092021980341276383640520692238037478057813704523820721137492832060524326804179352987688185647506151428528167100326110872348137475494034358310909627449940271581943914166754009067676123737816017694261208812269584556039679096205549301616671184183201975996931192716195414873579711519079741337105780767071510976552673066311453077203558751029896089619804209045141290501924077584637514326975543232370866264351818722822387280913811513895205327457566697102605782373498175532453899762278788230294934611787173056385775840684643442210173743869344467330180223213745012372181469568548731533237869115259980066557766578725533030390855458345378252808581761330029606855088073968251245735683707626341643252196973053338292031413884609232895050079793780817992880861399794511133253017067789978643251798614453529527958074548255509531790671373351472122554642436649273035668774321715971954397088052773229237492670420585433653081312706158864585983530675621095068852550006402349740348119116291306552539191212650914332897455738060090335461018273412769445275786770791165165881397501912413116771535502453048836354866348569330906939424878376690322335322472696106803520694681225131322429575054440523644948831261954044863446614350925813563081976189306394190346972807144411355308032807042719303127467978313252860408388043744317907284899537322502552672797507062676796561477777539966297440168708904823606767141964135501209053848969586067618621109402418528304545076413682739861597713583125772796980509558321502995224443756763069956511841251212798714042538156535379896108992072758517296073595898063109501815845647783454195311923143754010656019536100431317270587874871626159549498309540546254080907275184605661201827411964329501913257125843357098745020187791580827620102202198655807760041976712754527349012064927343497164805403477230046586096299775229182843469179146232618067338548323719772970256440887590980982086660670354501302523347655328146048796845720019140325308526552057758997100645857196334599492015420429417871983162191519881003808830083330690261865249317453846586956585965896993892936757186467778809351529937631561517992970878563749906351485277524877933773860092783293891577603055477410936077274983326404265764323155570829040666502705395964904320358371053993972309475220774227973381753820910820593610218562272521996207363407721558270413049274197877612650347999409956300086886148940513615914240948634614342804017518918500817831614757541262054058552007506411769430128849766406164895008656710500043460059081100741518543560526941456523440996768041872473192323648869712822615755052162712835525098955567230558316462263001678580715021512315668327708155464123089746238980474183953087513756769190690488216602314256717968393720258693664508818904038982013474469809735905520495018658760053972016828481223070001990881174634967581681432301591305856946228789335499800053543415305768775182488550916640420639284574592329894037228598192302964815871243379513903853091746363845130012009225780712759448785602687027985495198403369597231506352475469917935600069537306741869389034034230884320320605790923738016641351053233624873046716277079592713983539241481156307907591868256571452161345605873659340307754076691194866887155667298843640571248253903333103975604253375387881773641511712701053534191168923891702311311117178207487491494038724813199764026839350000236310618193037437849131013246467597754936888688870172943276236686644912142317803825330039791419485435530950802858964018653979077741672592134667512179316997777617662880623167611239782266830874290395651847601855952771563735465236479082691629969818515596728401861171700890014223004954415163517173235495074571867045677250523423179742443156627384247475508207163802973957444884941991774369620120973951124490898325562444407062659876411535807836050611047537021887270601181911842570939265154473089430298848788224024735030538988178542785105791498944545423417048506201870999648853822441401179567584534297102179930905905890135364999785031946583133305108911818864919754002349844344932840331289210393763141921636097185687984083937562177129880717268065486211177670187896019730593449434249589442314895361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1467 : Link [11801] d1468 d1467 :=
  link_of_trace tr1467 (by decide +kernel)
private def tr1468 : List (ℕ × ℕ × ℕ) := [(959,d1468,1359091384238734961931034716336486442298993087375972217377732224697535138069868453560337402002805576889137038981698204605496018843309012896289245545651470581225739573849615049086535462343024447402533705853133935148456027736525473859316195118858105563248239965112170009138886956761404459192513110627703269901468078212513482706088937253758444967059536894425122553569548157917950078558412173211964992134612139189625665763738395678418889218243786311277224653099446388234505030572351065949073406390795401394072342812782193513373382635544729628797157627643275694736910313840998409208623703619279298965432911449492423968563367878009296549351895885722735454913003959153395906233018392291499432657225101812708812449397025344865685123574212263412991666527140637543702674413997216215123668974836196855140278805959801547050956907087936807322376237844501747195543798138689984710805504873362802630167134001640634533498943194323498310045266525749910844944619065452943024024798785322899414859070117937605056891927523240718652639955694704634287756131963817063983392258470620882319477155476105446210990187095280775487705639669633352781788990278982486249442836101700138487156356055957873407567747515522561892445488437997204954634564231195152698324273320390797883333615389840376019413333729956757527979697335787111119267516609360236808330872701869024233949393777321715648408916119102831112696559506414028948155570355768466522478854277345966386051666271595387102984178381017650861247099301807645005130798461342713818480486165389431896801133643404418249842685679712112177532265047745765091108892731620635287809287756925618256422293267475694001710456108371165775349512656183333475885886363918312971381636520518522630820228223453513876138517462324190373731259382410884387650142306304316770492163280918289342751549675087059336718466149990387128745904969696567060926145001052299093712588980018623839304191362458385899379328351274538007116365117396850521360214549120279816497954375379979901845474753537034531580841869230641104754303311938810088867783271320222381475358555578008929237395360870387885115132820533987547083358612326686895466801343237160345199304700964423427117591993600799591457455108319663635310390682927400754258393753259028623142439241321084374990346332681569075003757649043355906937443343105922115234295995765718089585668275678532670747509833842094974443173087935575427820295463653993793178678930672211335469375948594611432966624291420289178646037387499060438727729325976167822617330151412670746260637213304318947607512056413808145330092938661066894846758543666796836300933030647759900210342425567930392533824175141543267656733530285461308587562120166942116433668659509140195447527198820410014385071384416241513511954616288965753166023050444643931923167493713682045570136977933036920120143986251857470984159761389089541061491008486759309675132312112480015085646151274698961720723186459631999767614193689581068165670087914698827692658798682610000758230747155380777291799253749171858681598042460870375694205809883654470290517554440339008939570330633168335352314332486725776023313226792976303688495198955663971058823954048008114300109676357807630984662030130924555892021245901948319683963792082012003303616689350688207401879992010737091979197622642780802891963847023525671191889498661375241187013773088439854376423218890736024270154411478914777567892609356057608495970004924214572783991045616348043200325468819830109628549746082403643993622574495511458354273412285157761034476674612704565973578214664457336017946582917215669411613028847412791141998685562336658781187029753293719826504945626740469629470542847016660249947322023130097766647854466599614926594979882681323425991788154459796197787673993220146774752452677058056858807257674813354431090942988789430268508057451391546789997361725340223452188789746760653548147026701647317218402611910380512613622658008672340327631550767204303314317231633936793627380213913963934399399123441315930540752473067835072230843812951698678148285814070190771570875885025242006642479915035381693688141127645087486519332325509706693228756340408610298029207674890940151131874685207655522770469217218798621765828961950981020676526174826351962104565625647452099409592036033951311211519645978112580151020633211689245543624828722320456891817041768453241036843174190661059341484330619407172083510414390332293421889380713878446914472142639420828392100905968179790212161004391108134142916155042964845748639696548103949002010565641634564311409612252602010470056991888604774971842753435478685491503406451641352324835725520521191635695897517369509987002763934981810887191767651520779643809477575719806960664585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1468 : Link [11807] d1469 d1468 :=
  link_of_trace tr1468 (by decide +kernel)
private def tr1469 : List (ℕ × ℕ × ℕ) := [(1024,d1469,17391664826399467339626078615733179343846127652634977659858567085000165157485690615098514414817889903743723964955672316477296500986515452246428679218730006433962787033421524425851951122479878392210105939181276848919972340910864186476238452676570616081398790092364829278298602439425127049991565896939804327467895392181328999503901550139621821215123752639986489839987471306392973377338070640070035912788178723735060346889517243718118739118329163546558748792139259820546413298717144370962437077203412302397408298956142951402083357630572940288697757615595756874351342541692562562519190991535369625749887367193372209747249829395504349304912212380358300634918853573769341653156717732937637175698110345700435421601919306084539477981762822413902531245286023053743731489804724982086672975965382013255643588295249243521350018764955808007986653560376348360386892556760103768853650750231435282664946735755629628174633398772087176849335656064701049459335255871628923734603308458059914976992567536705294748277503949783465144552732133674128448406797771226674717312649085533553540229265131114209020824496459370760215431323886812572913508577262666086929750146924179323338921048092043452525107883927282516492649476196167975703843369687174309173292871846796458806945789523663330853920951715246781466157758887504070854333378225372846346254532706348913638127675243837056341551136361068171188141218531503871860104982539309804062557471083872607111005319757621421974319036866897578148613703644217371044725815778783332033100365861151146329111701527752144643537989492590090722664374715225894572073077024836832173418459990464293925445926361495234420025918910597328890934684888684942150218025718032864031757581593658160498985414761068873892762903402303565658346783276332569069258502456597285619958797265709067222184424593382081180130873715128417515933209047746032622070323105473698840898022118802054396911421845358938190598683021723097417353310199623290281379142446344420262016079341275210064698589665497000195499721752063737158035836625914453870773582302074066796444968641496587315266775570723290678953095387750624076031736276783870706906470547677885250813657003034252878542668357821178942184020389132404072978249792724769362662830854915020156531680699451540319511191027647027049563238234765922656811957211210914531080550551727710711294079324343739206501323510487515029688049752937639783142784593374657183350958243680502564606883241377743575408945121188663685751326850542906779096826836281614351145531158811291350190860695051947929593909063702597726807616727573937146155374019464826003973440096414078959235111865742176314553773015343068268411172724785680927158626148253838080272753291340850414757897653852278357585535571230549127034519337049853924023686213097023230262794480860841024370241135324280702944537952699598777552883765169492419149303693237627503746828420411944309360844515531103908372677003982084770030970809639872241613045931592133996545493415266486259431886524110798192401349150402344444742429306210518484738997356967100991429425118716381502296450095290338015422695331273840267287398632693727331128408614139880174489033239906891557707223097003405724771823519391378197990358555367875367557637567739341087424543309041870294372385357739363614836075777324895325228864998413843789513154800110163386670335703543464115114064094710348811473889897804910901215707525490429066137881403911934402860951513784354017468152465230833754892539228961719441984424333191926932145269752120293920851543285585052195978790712537428183912984605747501373109986546869867000896769868107753869186114784707348147907739521881936064999623678350538920581262608041484001842530773456145060649320697141560960880773415728091951861877394396982777910803686567512348354077973806763874077053908476048146805924815674430025126392394139906128173899224362238788498129752216852630165396099088940457758183113339225653891148413819851817039108492114638648149475460362885881820657089862923053258422627844080421582095850094900328829877601666997272236624954008555167195620399537363015656603257749894541786787983408721453685444753840088505859879365854602648502382937322688393462116995335058382165609231066934461144015592848944332048397261229055188365360469179692945925047905886865186158505849597062082021433791746160579544437066948074917222662291173438790598911201087380505059563801234304270013228068699070461317690909053566446856347205242183779025972329186578342229273816147203682103099194028436688659020220864291962804918653686614352178159127309082873881623155548215033675994620731215702512145363036655847872871595533095289320529597649182067641188115450852277422151932537368784273228050110493062113461847383342971171159474786288201809308264759273035050352421280600390060089480043781326079001106975986693257681117618966588461731858609384033658408932347619988373515677286788669544837893577508537626390828938853317207316679562091342868336765224165282410617425058593906446456640326095089872281435963400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1469 : Link [11813] d1470 d1469 :=
  link_of_trace tr1469 (by decide +kernel)
private theorem relabelJ {xs ys : List ℕ} {s t : ℕ}
    (h : Link xs s t) (he : xs = ys) : Link ys s t := by
  subst ys
  exact h

private theorem pair1440_1442 : Link [11497,11503] d1442 d1440 :=
  relabelJ (append_link step1440 step1441) rfl
private theorem pair1442_1444 : Link [11519,11527] d1444 d1442 :=
  relabelJ (append_link step1442 step1443) rfl
private theorem pair1444_1446 : Link [11549,11551] d1446 d1444 :=
  relabelJ (append_link step1444 step1445) rfl
private theorem pair1446_1448 : Link [11579,11587] d1448 d1446 :=
  relabelJ (append_link step1446 step1447) rfl
private theorem pair1448_1450 : Link [11593,11597] d1450 d1448 :=
  relabelJ (append_link step1448 step1449) rfl
private theorem pair1450_1452 : Link [11617,11621] d1452 d1450 :=
  relabelJ (append_link step1450 step1451) rfl
private theorem pair1452_1454 : Link [11633,11657] d1454 d1452 :=
  relabelJ (append_link step1452 step1453) rfl
private theorem pair1454_1456 : Link [11677,11681] d1456 d1454 :=
  relabelJ (append_link step1454 step1455) rfl
private theorem pair1456_1458 : Link [11689,11699] d1458 d1456 :=
  relabelJ (append_link step1456 step1457) rfl
private theorem pair1458_1460 : Link [11701,11717] d1460 d1458 :=
  relabelJ (append_link step1458 step1459) rfl
private theorem pair1460_1462 : Link [11719,11731] d1462 d1460 :=
  relabelJ (append_link step1460 step1461) rfl
private theorem pair1462_1464 : Link [11743,11777] d1464 d1462 :=
  relabelJ (append_link step1462 step1463) rfl
private theorem pair1464_1466 : Link [11779,11783] d1466 d1464 :=
  relabelJ (append_link step1464 step1465) rfl
private theorem pair1466_1468 : Link [11789,11801] d1468 d1466 :=
  relabelJ (append_link step1466 step1467) rfl
private theorem pair1468_1470 : Link [11807,11813] d1470 d1468 :=
  relabelJ (append_link step1468 step1469) rfl
private theorem pair1440_1444 : Link [11497,11503,11519,11527] d1444 d1440 :=
  relabelJ (append_link pair1440_1442 pair1442_1444) rfl
private theorem pair1444_1448 : Link [11549,11551,11579,11587] d1448 d1444 :=
  relabelJ (append_link pair1444_1446 pair1446_1448) rfl
private theorem pair1448_1452 : Link [11593,11597,11617,11621] d1452 d1448 :=
  relabelJ (append_link pair1448_1450 pair1450_1452) rfl
private theorem pair1452_1456 : Link [11633,11657,11677,11681] d1456 d1452 :=
  relabelJ (append_link pair1452_1454 pair1454_1456) rfl
private theorem pair1456_1460 : Link [11689,11699,11701,11717] d1460 d1456 :=
  relabelJ (append_link pair1456_1458 pair1458_1460) rfl
private theorem pair1460_1464 : Link [11719,11731,11743,11777] d1464 d1460 :=
  relabelJ (append_link pair1460_1462 pair1462_1464) rfl
private theorem pair1464_1468 : Link [11779,11783,11789,11801] d1468 d1464 :=
  relabelJ (append_link pair1464_1466 pair1466_1468) rfl
private theorem pair1440_1448 : Link [11497,11503,11519,11527,11549,11551,11579,11587] d1448 d1440 :=
  relabelJ (append_link pair1440_1444 pair1444_1448) rfl
private theorem pair1448_1456 : Link [11593,11597,11617,11621,11633,11657,11677,11681] d1456 d1448 :=
  relabelJ (append_link pair1448_1452 pair1452_1456) rfl
private theorem pair1456_1464 : Link [11689,11699,11701,11717,11719,11731,11743,11777] d1464 d1456 :=
  relabelJ (append_link pair1456_1460 pair1460_1464) rfl
private theorem pair1464_1470 : Link [11779,11783,11789,11801,11807,11813] d1470 d1464 :=
  relabelJ (append_link pair1464_1468 pair1468_1470) rfl
private theorem pair1440_1456 : Link [11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681] d1456 d1440 :=
  relabelJ (append_link pair1440_1448 pair1448_1456) rfl
private theorem pair1456_1470 : Link [11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813] d1470 d1456 :=
  relabelJ (append_link pair1456_1464 pair1464_1470) rfl
private theorem pair1440_1470 : Link [11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813] d1470 d1440 :=
  relabelJ (append_link pair1440_1456 pair1456_1470) rfl

end TraceJ3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H2_R1.H3 := TraceJ3.pair1440_1470
