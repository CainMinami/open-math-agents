import OMAReductions.R_oeis_a380414_R2_H3_R1_H1_R1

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
private def d1441 : ℕ := 29072776457516492336561719557445717916103192898256425453094642445510194930867208622086424601763058008160556511181791805946543680442227994266932534623107441640293465722848742988250345050422971788116679515524194590789181272519946983718524179639654829481455899258623395967046550931063071334453499901263614416552335356239965675934075138718724265024879598015626448724413216964444726958896340733577479657986893881885064887228219060380448452644978975660215365688327372709929209318451763589202702632111362221846974019924424493699845119474650143094831594172005802557594405789499024605366210053451575523075477938639010429377527229461847567753275985337358818508353376813671047807028129279826952414104052182630614664661598130448356973262642211605805722274267131952949276942549769024003468017968396985835778341353168463082268020314597516389709507136992421600471460145442534693864130285425881288813384995039890721397697269024960463552946749655352537023199553293890078537370963114255175373400494929397790987277359978379872174006079660566085970959895107663636350760948586645913099505361011856428243450224674133593490664018008298308520676267961644215121835378584853266880237608951092345933289207944987644502107360718890751811717847042227186400212069451938207237648062776102485932672331610784752661819564995931027884808892410773472823968100149008503447779356254397904375223208252300134648639252945330267243846359370210673805068671879512279474674161386910906257169350001383221097857876560870505100454219393929666870835894648049927160147765733
private def d1442 : ℕ := 13426622267579312347349116404428784350430269633053085903806206172057318151518331837390185347259629953604554183508318291585778485108031586388684829172750427020721240393601034626066479575162102796218570107542933703633049715676312479284403880273059758309117816412000340633522337997349726759784199219979088757135643853204520802159933674122109425839541762856653745138142049969436588929722976807022789051321857655854617996107915189483768228392684807277609897640817151094115974233043956820181933832313600831120505281945474910454360324183896353113522463332409859397721866525247356488820350250521739945500237832391721295607081774647486117159286464275698557747783569041634587563543939470775918571028081869402209124372395469895319448810089358062685747138905524304558149436239701606709438920699761590842209559237314462004655682194282303554128280140783634026511555444853205928698431813396450029698452051925995404643108502664633302045323548959253186783782548041415493049285149868332075189089753626877085552359446153415522299752754802726327684249236695491932923223883993322088705899090470965134197756260550126475535498522520676680784115294623182995033152803556281185506414211113172181820874420112743552511146224627004329182257690651409674594567740550200383322761507200924234703237341939874806312074836156985307535892922069495434978984460954697183107081003780346053175878390969005582710394654688709287621070626956792257959990636805264560836659622169971282927418042595698401731392805228760398082111972135693953256826784724679422674695000395940827302975909888732484538488364167920791603671609
private def d1443 : ℕ := 520394571330359283766114690453285911096440382886660978976345114127478004026016355641229394210352375078164141505627804061659666115321446422348264816953359958273745456953619698827141372976610453335026968460368920789565553190671375322056799815989386948662163892340931210057877174218839987603273285139004697057261448922645584083059823557001048118374043271227601581706998781765875702723536689389926223688895896153587660610414552796658329730596661490552844717249647900143907377065544105824309556878775528307171377621141105099950677556894807361004174647419791853354424064987823963768845328625646964609788483819472589082970178713693923390009046519071133173105485889960213137238624277321760900785791700270999449653021201045316198388758854809933640347981679424542962970903663894140836072734005076912057130734750396286418360164263974792406093009766543129922443123187429868507209879981321342913749537264427977089715451707695220339891218496089543188881332707533939500284208446206626825683905888643153423735182423373971338813849317811515226995311696524047546364727925352192026318682082573777732721263313541159665950419012834874105588146644777037405545704889702811923003703468423702181165545973142651637042183148169240322142783417091072123128696039385085950155608839968313415640283046824804955378094773061526689648573567029262905256179380355318877690211612532785824117484785341665493346082843397368827756792504952864090481752735352654436848758404622852614742764791884999046542119472924519144683127062044553818375607766886690143814423710305376740964712680897732898951017813952132576863381783403141499814084558012823924585
private def d1444 : ℕ := 7485760694898603729499095536521089080888774944274112147021733138496231403296611328811212364643108508432477375193860434446801360534679743561215245898890857906345964921048096014875188885728807209164071785529849201632047972836711905622704853739430743746846517136536490862657684519488251794921761149003342381788370203372184361639168734155742234420174423932672440091947269568507177727391257808635106477529161122512728600544731782165907791671626459668029326083615442878404294141644925725568550665414315702172950338192929663104188626065563401180268520350212824215202696704383912687270654092383919128669806400041083670882329521907833666526243609721706338436863576779325102851440465853984949576277777971667983912939538553829371026150257780667193187445988091646631450887047203596440741548925477194102269392144258009422196795068435395456005034832121708745241435431105082164990936537093330596691241638677721477769299466533122334549782484697642997784726944175041654368698781849198582308661607506381034724046322070197134655490580720254149298512781289565920800797352724817086035495840409322919118352986628696649811875345931833416870617341604416058058855167235320020878274463842810046976722961134805163247743612600950330336184765272334623611945814897108945917688480289619615591408801804372491610332278160204062812651663985852755488594167277207787688458974058583798500735057618292884987656647527307037465349844018961203001703668631828933848205569081155234277660550181641341939079873036421746743796641948783387894710583188564046895250844525954390699072506053905616005266692123996099389885765871846010248000975589614038594996907415979556784021364421338027304756425152143689761102814303394590241272453160577
private def d1445 : ℕ := 3213982299143077950411196011874066518563516096863957950259642256382246425963978482155170347792515928866349636068452430434879739997641585265716919877861358282148468295059125271661417848483017514251787720908219953750897444207756470478262752524237620014218621230360644631969609867029260033936860233606967820247052719778976877214987090867979808847194481016751259447964301453356202144293253754680547307583308192155207376170139500802607817897194509343936729447142962195377407883381587414772258719036344102092089228509161471859085270999905743487084934168412570142633098675548328072418495842690565073342800067600970128544263296901569726317424662305486818144374480378590546053151089263097871091238499949586506516390912063998231195406853329963411849610415866037295636927910630773167027119424628197365445847048525577940912029852343709291618963109709506807551895828625979140007108839496124412522423922787729560184265100122573350691684339445879798649318305344347964189743862648732476519317558974115864312330548429421140611868927587649620600112438848225021280943285109552419349037879771541735778747139949311078961836905124186067846222825868206108441687610658448868778838789441684152199447185449619679247593220204164606403275422514616339012077659552643268121645660075103135741240587890719487748628119945343089735812750345252625447469486425342348531850907751390261772808258701159470974314413762243488231724472548041079678567085180393198693098904939597573480513962296689672569472119701278675687192199771727437606629024695825995941917053121237345592817709287990033673637284391795802200970932422143520960563131010372458461507035421435319738673435289800298097123863297096085219525628469689646979588126170953994923400156240438574712137315425113541530139780577
private def d1446 : ℕ := 28217927024026152141591827270866563887244188898930176048887530108303194686326388268706430946271436873794393958544045549465947335617315870175455927392475232128720333520799263946734139465722473555197001639587994126743151655615950683977724959804323165395830690249588710994592383590502233584816987335098776415399938995612247585161376332642789094341768198992047241205430740295280156986757267649747659894368615220222036571586854083251891941465560695712103160441514318677615933690020413356398243104536375914727112729900132751554726426997613468672601062172503681936573129265754283606343489072704413939022444507959390859621071372711206503111885005716793937583389611722888106343371518562360659213506138181225272657074612814895239933607231431910467828889755325389830378055535373646959693468444242877990842168328644310294107610695733945437493792015155936784652308625341059167140951368301353340518373717721663096460602717372204511410706588151782884076597670734643957446229574472965569028775585023771002722862103952408090754105951643035957169466328514568015507119281671268066851102259656472551233559887756648856364810536223641310756850967664364797578895340671531811417404664631613052874458668929370091079230479340865859444731245118543474607467677363996716100123735609920488418674951053916140992481002894968960359065782419151973332854920140861036297599851542029397023559341585844719015628434784608948256653632211068792281196479736910310908743316906545853555257005502585668778434035412747529340654186453533497551002149886349338388201032039874418836570708962065199934267079816611690431448593162872659420364924323667606850339161719085071852912166304095142770899992965729494019708045585456218320368483007220937166521306456904983985490957019607992151468281772358052274572919857
private def d1447 : ℕ := 21480250010172191544194635510110968348039057939159761605614041537880964727818814156371324916962971664364430508280932644930988976286321114339875226519594833281247063303755513754069021045264204982750978675326283722649179418938154699710822021773199694869733914349287225164457062320691406810390207399991079729231396487591475695775470862840659308162597676944628333191007003736601375566532462311726934024127309784243070505498159031971214430667682368470373051072065044293538986245124355536146662564135353859180898215973444634057111354205963715540541283040639942063952252453752326472182916882951954250146782054226651396599306867207264311713800471176338982330157330604786415090177515344437364679225661257541066415226761136645823393319134631179799060531952141424486180254910479749183197045252175485105704894529152791306423839398745086015543165574143289218733553465307747251974951473710396780850479593201503687338375576478942491846849251896780575193916013077537951736145648795134427960024237720872077054993225830356574109840664327823931152248443691438807599107983022410786184886116356804140564560013327010503345736443479805593128773500331325064345298740484234790582900159148084067370069357524261866368121191533029968457774265262732754523002382986423324871943454763408543057486032933074457629331374753837490809527909726736735891258742807635319377208332063241500451636513495044058461273466104541493548453320605920236038591046642624867128270206140358868103677683598561734927075187036359060695260141442113346544449125870333973587739613697916534924673089701549180633788193922042456796905752535315821652434537113195753422425344213326820817659315512895127874115323193507919392072849475930230189197626621531515057097159476682664370241816665494164111504092136731979798745933849082572271092038455369792442952215575659580626963934511169
private def d1448 : ℕ := 3691575133685045870260478936175961383613427195604066064854002943716305886795666175308705436720240711892337887806768620779194549556183812085215680858960325223627673427247827853062473611682045851863831429852698629614252980207707470668731902919480799794013962871143972282960669149860625450822986111102347263298727338203847567721349869460024855493671199542816272114582157027898633370542484378193708463852636158816596539439833960600480914398031809938592333164743234464934632141154403897031382414316144494711849594773885064984081805860835679685959340658560378750513847230169750909292709949164541931153590985227865913711625219775218203832105693375619803804153587036343772011226523370281566854587816236122253225385125209854941773270480045615238897173864855314462120803067652299443890508445533731429584558279494059897388586196816740559580434541707546969542611739391253234613437938024083399748955568566488324824790496424896460447203940837389911061532210135640876131578766895050181592692788033154934030226178141967316232564698141719400735692655160801635533893756617190308933394036237993343199128545343957718666716796148413371903627556956331701939615930841128855738990462388864960082183026315489554519815110550777799855439064296678195100353828453427009230109954952563763130777774784216822688955361482405325993697590114268138933369784291451836157152486718353281749106039404302890049616270520916656903985932714772594110987220225171881312123617468538856416691415100570230675194227132281865488387239934835932750827842157852380149337772473130550321763289302491129228185557334038968205534988231225997398347406125411055212628387200534553528508769659294979660094710970948413650757881234916385639932814222388433686681555862982420319949105656092346567725858871719368610183293957913303373485702783355650116577772290846970763008358434836738749202324747713298941344511974746936109540938326489473417654624633888055556767312357118959153082161
private def d1449 : ℕ := 1049256258972860703607785504298695470937016237547300005439095763625380247938699734355915336799526672466043072528491183148687618503496462538229653012349446200073276036994742128101965706795238310418090121174397349070315617240793539323312056104753996407638448333728208902293976664974124057016865240582503796737689404740586170277720907029525216437925687971919028956167827672765083979204033992580426235174101827285036495936948180132277207076971841479180353488039220722673950849082267925927945990257947034301596674355137299318914536492645193294772185303463685160897390575276362959677053194935931890133602903069043875353949103609175030727432740987436697394749996925992108926035568444785172714936610164821472492107745673134103094796997291794864007923427696779619965357121361741771114474660772177271091220230717367668548636243149032896420892463930315444326461390046608815952698423908542775394486265894905543732802744568842529668738046916582149427669705712912455386563104587170317746854865009654241670186726314175568315944017913439723750431741308745916819828823055555052599305945840370001070170891813241346651197004757145490959018810588267820051226553082629063654463992556465745064249546878100677846561927535242579645021259891984923416116618715463271157089859244328792616867146381542683886331113839465385463381566080348135580162289171043027485677947669683697029502454099304164507139002945292788376470972187106291129034769048783545719137676725826375580599352330026530235615574848369562726235581150351757977055844250672245244120682698730139433604686428742234778925930375005364211799333696838718588845548364043714620886442730859247234516873380209726354492129354306866032727887730031941410825359620181328019234683600181779375984634218139349538639612976448019941712125857740239639778264616520682302181739282135940114491425510301280974506558576750177218406649387542133866610653659879723825173131195611463728641186099838597069683199446700023286941289372200420920521985520518078699855152646857936685162753388115043995877088596466550897142785
private def d1450 : ℕ := 31927292931060077694930280106451058607027691387365824068140500593431132529855707240315067117369685856273038394031327845196397698074266547943376367087541116838744825405072693905078717363219980206219858210788834188598047523026867561160772067457107584587610342728454588457264377675336362717855769270320652638740222487091572318591088550459528437166347761183204144695612054582432453621845315212285827621886291879251790422080152249116514841120215176851652480185184142176388785654312971942828590898831161817906702345737315560837676227675847183059057643258108085053069468286357651881557600592700305265776625670903606139183189793634660545667061740872383080928414247023200334554240051501230481918230328266464553327415281573190349642770620657223289206838270203572508985507890398658229280139655736159362185104898756905192668919831623869784180010411612920847203268421514641286083667126125667359353601044577005756261619791860746990768805536013994065064916886407320792930179149934571928063803570650527356895555175049314291301467981320347808989797165369588006229056729225377803871492251351238864375386466564546529972636557923582573960716709263217125136410180535425865137633130661480949833418158455162678778838153408620264491097678196650350024036396578890576370191853263088590209599883087118486668280556596595674698688180875379479281023172550293663046591937506299231900426875546966686310153119295668476873114368504460522178916596961848839524301591980645590111257104045283787922369592490758981056913959653950827532613540304842954397299004449573227037711442434712420670786634490708841142937457668092862956945880495698120607190471460381617237214567813647863672621783621655491656386450703424805481563822273267546744798382037149455348595078707698202177419646313306072971573105357626834142751013713203971591461223027740920985075560336473689421551967947337064038267697037799773134104646781694279989102903556825724718017977588154020132450898232707807512238040925992395487323230724833741112511904868608336863679919372456211242208050042950680716654639591134762811143424686717702402530190862651535752980769835460884370236878064607370966081
private def d1451 : ℕ := 470419161976361984614184033978919569158291831750532654576216398124805820009774833552237955589874408640654806719725376297947702118808846887019265167415181510906698241599584723926736663799499872917904104300673644327861777787249265626000176330853457457457123037078542765186199914855373740897032176098680585084195187872532233521500524837346384252321184306046204610577633516095726532588898322273263438747166996640697542930578638500829252896831202697920339208707935569237496820118658741258448336628279101221733042919639008137009149003130041430572395179498424488652801146367624166296243290517085175668336370778318819668684490972970322901730128874816855404200033959353764263842709822220207288682810478463366400497054957727758495890979957271515250833563160310313405988396095230389482986864430598986469116580827115560931312966206801941175972108124466236362729667883219430060527542489756565135214458136387482282968523918204249924091583184788529267251473837724497156177174958717071119085861089975288236438815111545229434961242733577829110878800731836624796128399079053246564719708334612728842375362133762674803676367409876577577311813026868781169018983880306128538968184415866748261733631374003930880052013700919865539076480292591218736958997243989685081313173925880033497956930293947897661434882328832947973510380150023968369030138433304201349283563405630016588446069801783785673138413042162919075493858037008790508200126173168342479792663531204921629880781098651999290999495649838708334579617438773577983790145111983901546479256812283724202014045967310521445513335196191096638712004109529350396518830529049239990950458470554232917697778443840131896290899229035077262122239561662328977742437422856363110935352915472243822465294721233557869509042925730954365327242708297260889556071912515068035638047773056197580158931574352752849827257353437912997157607245573103624400229394026469317363740697091134680933337647920789522103346864617046081161713715306645645510853920485947325104005817991786113122308519736437786991015566276790118978785229617088727499922251509194192830330887895812409628664805442109151609754862136567629623154297668163239901459548395462847714987509425217756023821003298770609776631419537009
private def d1452 : ℕ := 63874390228929216258748658883025915305885861556710925880439511516274099248580076245882997216467452171689420019588148098706841244927379915503621543757874197994360121371100547504133793527177224550026839658580533764368366704198613286935009621444721393302896065209918486025525934599896767642475506531140965314465043384353693358358757794589941189599668753724903276440774402424282802245434028152414228132103549962465931088622530924260574378971365062757669962575029653960601829650944960590950050414015755636394966917938285101329452109320956563751279562365824698050025537394778398882259142347284771374485957543560989903152105211094683627298475941440821951379992877218469507034914004022764712249377435705517643942286883025488506560454728046714183426726339063423932586575175966498831509795468367316408556080926358009473020262714702544232432625784418565048128069896322081786321602055260645659301455983095330396895305608202438516294996125312887797125980291983659401261840160700568525314980384300377095857731516979304709672231414156120264375341457256371409152736603200378302496572422658503241199603048750402204515634553957486196545422407036722836243684109113504123464935699472736839372741927093895969741844210757473538557973535966495350842079783104767682872078684191224271131085194651354103255046438616035263096092005009700821939489503149278991424390368456430054705353504742954491114509344743671280087092820947544919424886250353722056241227319294924962417804624626298507387065973927326895020451041763510255761013479093907431328536992855210887044938401581637202681385907036926280899958634074634430972231832985139258325749276107346204335514881181478619837075808421164243587646842854769778316782630769496245545596782633600287642239245089422866877658748848199679607036440721595404475875441916741768949422404035534781366533697235767646559519043244066377858545347297994018025745565926510010444581960532775546577344980485997738630726118579508493661259672562460940633175879565111796634994410856479571980796100651065746776247586102532157022574058507830181777442601193763742474897729948831103098505865980117859235940444747128172757786927191342281851032571142316855410179458035963247615686762795053303215825865619078629105504225003448559098845565097098321420731322850264586828116983345364753456242871969405711574662369
private def d1453 : ℕ := 44344558207326036807823178784334099308698256198729230346215272120366978055062080203946368991378284195866138351415375620091375290960639055381315028679672084587474632460705481856780115672756461366816636772956988471189337132607217867897197941803462663974964355966938765536455978723091582162994781918223959827211260778421002471115176609220619993809310097916228075012514703413158910064972029210276114562398059936641105734107930008855359499759340073956218706186956223821983014573422159769830664728955917528424572169249183668412294060685153318297200324615127157924087185041074971446272840884056844629422062264109216898577798927115096289091529437395237966752919350073933097702963129351480135485742359944956918616899564884484727768035807259227829135827154514416100665547838090119207047213541697825877149472931927441654641929004712856606035782559015082350822965981751146208711552635332897794663635057278294232408726876685111165485826826983677788450041688922601135380990703347521358353212468398885572223823843519512738421454295943538681209209650009683020987769165503250868121050077640312979295594402472537010084527383652331420420652178051433690369973901580373438257437584109615434994774119822684371064480165877505341040074528355815375226398878065524710087160809684123694562016607681373154722705334872672409582098549654169150161064817602127945973117703923653435861122068141543790759225151314098356384596678287278118535860502764656457630960467901931387328402353922504684749842433038366491082830253541451023542646005592925534440312388490516341407429924232420538532962396672562648208470561646535103204805981047500039686357151417763713980169366540590726111772373528993368963292532481835399571353260659988653942522432681350854043944248101074592023953326039773817932836339994583632218813059552914504805574545380476154620067815223749213402587998716440959584165039134211574591618319041698599170195512807093500757363189347656708207525883115512727179545458906687435224049517845282753732006856748455503527267223805003716598574108710831805074173412685825560348274250750018493562212471469811438034236558904368872172638180499207429584389776552640903720270247993643803816597587990456856245581669005838356296751115809472013417224077540910437521608539037935485784157882382589811515614065573025917456515539811074860087130558523983461851356596550522246542229636207153374088161922838989801782243945041071583523889391125711241714180540104657
private def d1454 : ℕ := 562913459982215147380614018694487773418291415088685234514732928431970627695169354666767149232623610395358208801963152315772916574250856689859886198936918290402037878522009893122418209333259491607877342738749114061651534603049700887595921945972829648100324762292727986004182766223896090855756655829100155776894433651207170809626050849653943030045689427741750055834163806763194949426611946091053551563981655159835559774132375547825208439427701963936537760438672012786971581004708777234849497027284579538574949443777056249399548978415366944819874073204565928876316558730145954435031948344569201077537630422841474057745915553631486906812766751702242756620208635115884917231712876693473220511796011506211617650035648777511929657200289000390787190751810716124933026071866310452909583091945583876048637216983351180342124969562186352978722668215717084694193189476960186314466918151170338789297418341774919419288993152148971786674715978752316087216152248042397455861187787609035860951186913104506210517485567627509445804823129531531392805875463331948527329394177570316088363166458018391680522688591893744083270856696648850427392935075453161962769895520025729740047455996324167008316726538028489525897001570076004952546194271976113436250549477151799434289512127351122498066166481377541906011186830514161504724879223809262521213236957489360436942859352730431660251626387452948605451949635728080561252143601110744990247418962517619029988329563174448318396819041339363957644686202349501061582568075506169665843874250545495759575846388548410342462321027346880430056808180281888201868554117261915709454285464069362772862659894870019039779963192997319095775177395854878633978492476740726442995366862451562792366487393122913720591504009262843107432011270534614781596369825342736602003237308857868840560036041698134220174478319760290133667533268999921664504110737725214971790983710062857889815074452313021797521217436249555694587519489248897475289603133841538198015053377225184458848358461569816675229371637432997345755364766052223907235988171602820124059422121236024420180446421790899364454865709499731659353377838719203322932286892286388258042705118953680996172591305611396207738217034549766720413929560591284330274004515313633376283553740194644647136030500767891711254780808161067699414868195354055842807043904652665414148968034152922803255057989939671025339526276916520915734337473344762691898619352560259066949553882036924623519920161962445080348928654404857958585838554892785229770745468208742970223464764380644644089010761624886229022973123275637803880308445
private def d1455 : ℕ := 1488391341324653523742018020255450481229664104947515081335273434120167363773183759962236132209854112858296198126205657205926091847329775264874851535260102962290365032160583214190126479960486382544641543285061294697238259333264512630197972319622342250525741523482668991694694173026538050955376297757399468884908381198546628736144722541285301609515923835935922703941600996295395722161493464624696610747458738387216999300657816738834359104867008937731840966026762057960768922671242734414560239928779351204562766405022078231162369001849574835342898704139594205557173780296728788137719092082728079261804149250442328749542320593275605284631769537020314612932056334890038284769862553160840504984558189986149078137899814152319808909147930662100262049033907403472506844238517734862218002828968285638550712038772239443703463004513298935476740412936012616343928871939949668402869392079431484629216238946269793132096686586327762663157797313120787975184511086609126606329193981297433444428857649451114717967426974991702496140236097612634275473653351974882742297014698221373800148000483866590240932032206391475736830234529779797108238414515561850276987636061088281890828807168659042080600378436491489888474794495872314469402212530435777206641838715633966549472108550319723244155838287833441892969156880097588218875239860594748350794005359392973218116234601295475647630535161521248569448891359254657422271642069205646424187831645018553688675067514325163142908048221349702653645385310277804810775305681820158813598044649067243470758663832064500185058365679682107070073499402384195304940860974471426827679730432652346902525796751360810301068113549930292818938463418573492535935697083966514165951621971355204235937916210351016826206916937184848539577724688245494663693416919592318731771501216955553725864875832630478368762752388772745982958316626527135496971994719767675879140896994960119983261359844013170730742003359336224343743907839909347563101869487411467781257859099345991283964189451017403757671522924914803780612835631436361372599279624845599788902489263347589989893011063570671067461139307156476577702663733691815675930492372919741504646577025236567853774919288368696055096017484697821150372712255600708053799417415285301046867425518223670495916425423872880405270125619633654107701803700271115163976041593875709065844775035130468744738435555694138761385781855707321786239868142555263981475399727045881129193074489462499597711873642709040674051985110905738846354068115304093459265100494342543002146449110940150633752665923328932686481681680084690257740420102433789121173592789004636693426507925881349586941643743312246826649723331606838491520022880963828133514923139536215409124466865
private def d1456 : ℕ := 1909943198866252951395669656877333394310269098725911369517183306302851827618041000158797203342703832558762889687562463441561033913109951334634837373114559143071074478406704891337327361293543871618568183243247276315614203028408605184513935966186354148174325093663145636310620507882504312907049184866466303993702160941814146914261116187640626851668195340869193789676293866730374122702687248556298865259709466495717267373312589432608445776827667120506525538905559021887906147432830475313436393620625331681106635941467540907385543717022288068558552086038863553040702108824171895485181082764487979898636969328735315714665100120913639381630861254089415476032021002758024354217566760107501194321153059431962424192334262146228102563646637783962823654360922491208708083305127789048266253043550932158937328653618603081540973529065841389278057667784513571683676140206614290385788424843507761724231885643450568913436652879646486667156569000618893154447837126865037607354234046953517887961034088795289453860630216413343743957922980420256747979359260360300175816963350437515772266654492373170650719809026586690400178272451078862426494033470921928019436667360735473736069541493274371918789314328740376758064380394103945074738766966666353087795319942477647916417139664698068443777283864378146951742189378104137497143214665271601098004567736693718296739495459932035434598633560511970245914173414542426330634575418495136044976773354831424055384870409681622828206626519996705052663013472784336669955023988685703719529463276334733565300770446487945460791499789452898565255833070827574426055338318846360521404763746005229370484953671202943219942505542780701935688775074093855869374100410992652699003852156392377608693629489497789766684309706228191408150224942040350822121929634640643789026201697193700966781384855922924643187148601542325600212889958333347377242491035832459314405810130584054757342051805073482841924214437680599695135120076733603788182085605381670879030775325939519995409803826377663519979284162344762680731106267167222164241721221104381326964806708327648255232205251458462476928714477035181067951662170893455822915007726243739831198677826485150161042106443092667984405766243206369486909401901866679558673509600793777102778410847881434714531994475432845650217199539631199562317420997762681124052472218991219730750033910395859513497164826525697612141449583996570078805755267642129148840241710341122848319999153500825570381041755214468500425172111042565699624822433954798702758788010658284609554136344289848438901105034223833792613588094858745249047420746806360459303427496204687443602716476399052321340160647373229256611282206174541069120161025559053807795173942620338025653362035223656301871948775535029395447181301505446596415170368952650955478061689010674800111629989519126579873989236064713205057
private def d1457 : ℕ := 17590870810597072879005136844222197727337854776698093307350248615355859398473201455307362750995384612321580483494685647082167505745236000380416280071679530364031234617995125394476543391406181484878908885883054430930563330977881960346715285627778567569066837591320740737539129722701656201992092624452161792477241937274395410899351636576511627184397644278881881746685444785951444012751629676953294158923720844184823837024187343060789353268763735313119354479915396669291579004307888551539978963912256336858677240338201260574069141923712196681059214248895251643352557273656501411599876374294479118131959849649947782400381460150635403133963473891932792539472007977460538082572034982089863727210002384793539743558967274307446200607118609345795243201915332099501705015400128959628789551548873779182815961416181441397390075888845775937171126625936793228475866994601183941114011925534719973308243813024722841844996003862934427978747632995498229378533507203011058484233797112104755180961608207326984652845868059729946613354860908934332925057618498861262969243421410266286093759762637213369027016972983285485018013681026364448728847128643055184863984115978647805665722376504814344915261529999783243415868528468214749757150910533442608419670216655878983120242536338271022805793007574736881214758956103206705449085634261861307455170492173521636557702374795766314707935189158979256929854503420251741259869848439150665631159035939236283886170901737770657217905734601637027218055350338443617577060448026013662266084623617980279872688904599406064178376120357232433653113025574408759614922452865615504743156956816304072201254759432030918209093702207062059905321852989050303926486503109717666074047338343559858025144463258660770101906276268690466755739000815350662161776767506131534682900694509789047999729828837832123670009386461540834137201015314632276397150135594730122558964702730216322520718317160781641272685497220290293856566862658269038246741874659471123961681641964598608195400383741387277850765456953679568780710420685342548670025448771609910543401570316848365084132947189477952589662072402502715903343590747884326564539772189696501163038885675644222063709007113164457019494684978924047482849093271518780315690433881291781614391978167475345805188043145789271400502052955418555128811075204596111910055902328764721689172630659065543041110332171481412094739021777448001867088814056745188260531645050032430706587269695594397359671591046727771965526629753703432272380966503187916746253938790561693757623876891014918444564607099639204568095372321140682980992466414209435714854323803266689911255767236933370246011808318493825897219925560324415775675334589556463839690473440851180866019514263289151654151414687120047320859308765724962621461236249551451293421955325038579437299192117596966048971500685945244432753408631418555186753807946195237611184247024650828653495984402472747915507332275533416052461821039252304783408129256429318588684170070760695264067588636646842990889280808504695547232871199239334985
private def d1458 : ℕ := 422915529954917679486869709734371195898375583572709907800093720193477792889164245456076333581393066358818399984649372848821830883567746241882348654353123629303613127187787460238019109254929923662858654927507305126026173158204693709546440829178113726485281378734993044280629619055697661774958659838294751917070175442506712305396746258169069897280558208916568985049386266519381276192540584651030598709193190731684909887138620906895931637434641942172850767397873395990513894833721514325615686254725433717424621008588095614511649281770738551197056014726310215201657157352188446790677590466001902686729749427958004775588413813722531938068400081210141060925532418436543973895205863854280253349841367229166715083790608124202330860544863788602692790212109021203251070547864595594591004598040288045709588803359112244331497684823506741965302602999342930090257741596047869321629561320121428065046575512403001653862322402212593757507624414214147508458405554825287768964539989204130701343749328467901648598335986429752058236638456117862509864612395972624893203536649418818150465320642510087949870919522837268780143818803293974264116902815644278916894107014164273736656172448152304817809523844484706971281444887248846815779827926641930147062872670161153015529257319906091636861343198473207209658861577256078350303975380712542749684854461761499056682549135688784333737224301563901750394323638692526296962664553600497240010578307656732647691684049634675843973075948619753878231767606417914613129450578566212433561803252951780329513211242160183746250614040900906468390951649524289285244072110167026795733935656084288799886795907980172029833233427495818138905618041529169931019362706365466014122399300644912387859064607966680651445108254782522025522756708653410383378057872232049796633939323044048486125844399737959254999111707820570571135257983829263922725757080040497644472442878325172167930168053221592582735058683286972890880355552919011183390248208652946515704764962860294095043920763822416627158671814543747186869384591044493185524364693750906834454507079240415626685171485492692929551598937988495718362708133985214993623865689191567273202392208186000977146765224491217132061561723509502931612167793272777690635316932411775930924992757403901874158800331614740544958989321399577903075496795812377319367953742069440280443815934338795139705597271737968646395871145099263894098186618944411088827981467353888170890165560557380509413838865666484121571190162634209081897971323246368392748406355148356903406815882189790943106493794374218287055646198185512071308228873863666041511593520903485940358367137538068639498607955801825593864205754017240581930462980802067334590276260553780145409425376096467620614156730598631257542188695631084825322235827749472347226552630692265143660750037826905675719588841215028287182578485689507741677062795782387637977085273763672189226375845588823699694290542278887487381526776689905096872106703388378772406695884715392199477437523554091568071097938061381280677987500915991265763673172181615066623753815221117418415124511062602956228323611652381486492700932946633750886869196239280527424542442258112304061559696841160807521
private def d1459 : ℕ := 1125610507036098775127138814457909425252137053521450096345125876679267018584409949178633012851118315482150545511889581991420354486313855458364219157315928852004912398150779937177209135336652423426153464448765683989090572978719243298248186134786025855535122752190972065631431245756398385002335467993320750852237320250621671521569369153891318995876233206822642721046052053734935024813567095438735025571736832186852539036650823944154471749971684331112119693070959697998896121827303146773535846417233751708397374033422827758772114706399270085668280797225063693171500579446811387257179356895583395076281034089784919746783029570710979188371855558598544346422003973643469548246753683101541399845648294843674223476718125287132663291605494502860007280761596719350957750073804286995946003111183769793593483258262090354864903739524798528468946115740128928792921041733119400885470385935624806891878497237596525819114685415641660448218557576976839075059329589939049187541670871771508297222549028756398535333487498944607049841848344128495747476159786428041421204808197514212372362072985930303505957567047747117048505395566061502991771099196119621438849954626383058583583967158690704669807007120461981545700372972254341836625948099486476874595472966014307804910635804223381793001738507870512893406215034250440614783230625367808234694342995246452735315364246875612079505651302279930614438262180252458691178368330687839954450101044435658869546429933740922239029305900471079154715408553863810820825587071352711365732161295807536892607148400289085067225085261056843461264799056893872633944008206491077172148512685365629442710340400701470371240340705499014072965179079582073642725620577290910625949471638841063294899736747443820895563943768399788530393171278883405869452635932812449078531441747802203910227263275807658404534629586927831208477790553181035136706940068535350823046290746155089722639696312601505615835408265796332165582205538421793762092984538427867139814880015835603062103563458188699031992365481533932452592232010405593535007207972466227080291736960215145507441424633166330433452236692536233807900525620164635834297175561252428658119738264575908755624228183517424426268390728498213731202029740448473569995146359571072630896806890986682413735633442941080366173859389020501502205422834852119351880532754045687492973682211932294009921923729374421367977493672869273500675671878602945484170307861752359029200407003526647403193836874770926447812350957387002474796368762421029862008138709653747206930697140399318439601136959337140772725670918451418089737261549452361377369380313129476781006124734697073516697959337230703030949308707935219551268840480832442621086758943702173000918155151959554886027108161559141242747055434168771394151918638231479546502092394780148650228603177558639292015232519202899557661726969123045499602975297051422237221227341743633742627506175932286619053432023460218619025710784735994193353131503677963553504256706283225872726536008932901928659664763659419608767672309629192532240008840340318348303784633886581775463311346098453953511822336166813641102385908954946352176636749475629852350421801028069595976259973462177305863212885773989707920692169388703356729203038779839071008910569443773998446107269370089401287316583933864914999813421248634976109
private def d1460 : ℕ := 5706289947853014724916105787866336852473042923666424030887202275772151008029592732145776762119441753008974857064250249893702285497280093777109630355993977828583562553848880376133617794246530322543800124646177773872490239231876232540979140692541240889530517952022924323108572880063958479131681183855683363829483765422035934352919937689880323422769117040676036187167266639884125445603867797601757088622127011217314002586106930188150439631203551349820282337370534303258985708862068456566116544162440621857214814960665261584681082177779784002500321604496325558341510282145137994206818629107028506594552937517790814533882082236638722808992722373441694447565915046781618854110811925079365021847634433597430358036578612468169648615918242183036703210510550841560172701940507579507594972183179069157262334876837533526972091113047394625417502055116089796709912525957956931195340122410061413492547857092361966440850005395982726560192119848779246051912955305770707682556950363428343754477299480823793923390798210537019433813665604943099638577610663728882379271260497429534727204453563747250481872162314409115410171153049302565079888814456466189010200732125334685837994329688696093197463666974523163809252962028981118857120913869473144853750224240494399078565317691662119491996507937758664838449029506314452543988727022096255007761404816566360818058126658668523998414906403429080517308234263088705105502446864314990139118777413141555960817844409043916053709646364322186975324804067498545358454349421476587266222268797845415068676094570047839002476727077248403239516754308880960436757346861289086980403915992140129910356870994630567706787771401343419277559213835882945631328690451329491447056189013387087330018395690317002545019414449195944995940216256171702494233640775177996098701818746036335447673630271937267185457821810507930111474258057850806635701164230984133166270116011067356290633734954182890758785974221565364478519726363702765087182028996982979146753394167895041721933437892375971479906565218057749865554621068401255565167706582305749388459669019926935369419273227638200024618043036555152777695403554670939175136738728252950927966655121142628354944877988393753189791476200951545762566747518967597043028300415363661334950127816332299179866296346071146841254258669925236663120900211949416821624396789608450864279352854104448391071306338342256310633765388892201323285621538446880859586848269040808699983386619525621522504210190632585803264229577301201860007319592940199882355112291151105794687166974657674868102974449509832522174964807823163272713134883439906445218247449714577514625197725591670901249141721731133166611032996656581398631462183570903853348312404394341154789403917361376525762454801989481650591046541255400837949278014603371338461641180181678793831594770053290205066786798719804471020963315252728479329090335547919783486448887360560057325937088420678121068828950536435238933495256809503198337431248079195838088280098458479006131951946258473796236108355683405233038556159832163685206982247575812139331103807807256397929572206465003082190325642641919117899614431422265087069446020683469875133638235783669441916577945559763337757567034789839992461783689512373234794918641855808756838967786848227254783243816395242157826816944441642769605897916444780552430767327581947572024680869551290367029948465094699392722824871534434575612183955904033638911034076112418653287679260897087433711742891902034371167117839138996764236183858543066520117261141345
private def d1461 : ℕ := 14994360700903834280483617728859253316536480628657142400091103679548454523340923161135978587549924213685389270342714534475771443402316895190460291403231577674233910317293945149287986845582737534450458608267329764724516462567634373794851864651864631096831849960631425312186908489417361014269178179384703341304140337867658178193815274725168217397487034359636499741771449664890795237966022210510213988826599496731916958268889187350179949375228539615557807040800613180461588762113613465927608704305868114395686958700007138418696077665939777211783370682284635907034430128111236431147164891386232134215809738262864769614545959292510123602985053006938688996378471811195011808206938094253019433588270656250531640363447797303718831319728209326232061401884588689453351676756878902442630203327128202935237580455699687855422482350739001004091961116866453714490880769331330298205706055571570496337521750170377998053676512307338874923973894087903113881161046140450972894585088015026513574669832438413132090586210000115898972694186522752387526353304094000022632330057916231398225631281025005396142577705935926604465644057103891904662553780354520010251881175625974151025434815065174494069171166430550237087911787797717829541685952357690588987244389937958598398400199813854038704140175955781325230751108478456949041314085560582631104866467672349360352516464749178033425529236812795580105928819761509654068983364236448774732578526497262132038651459640561489457905685144602558870837468919524461620822435847858444853482330824312190496157846644793280884781047162032002792485216066364621377150410936259513773764176414458837099160495458977485820332187738428922605110803940207996073128842516233964930558656838410643851870963520721609761586033515141166364438301329023540281883712245551347348450814105098482884190404837532981429619855955348865267618076304176115974192439580216898063304387117339461664406444400344442555518345095362561221827694641659156409663275118173080398696131255399935023232933360121370335409992111792737611766092352812927671444865952634455324236830139294463783199318668686928448247075081127098894034226628785057074335469368599911145233564697079157588424274249376857696384629007247421105023943237566135775505387246029978703174902956591734576090860602958280389599588106276949513572617181316629936904227455036429088858346247673681870843272239096490572030711751773238785780175949077635221763622745246805921412426828297867313186987605469415589836952688838691080173659654766373667282995361081455509423405577430989479424426201102843492722579581080004226346315661616522392103240897743798622624921102218761693047482274894270464576234491777321219098190570791049217498604031065142367132685686289510648536886866144927804916672548057577961045612327618163400775313334766273627124616908456053640975274385975706053805996285882776120636359187400309008082128878200181339939030974683960469608430029899467515778692818197444284095157804268484746761034151440959373930177152681547745264343410765450298192610189604058006076262574879404246756627992603832032316458839703419270389318945448090076996774565167253330371705930152957527793494104577590308483577047801270603330389086147495373094797571648405264421123473356370670427335160066678623260760329519179659088526014363729194081627712380344989196391589943333111324082087638232867681547185122691195446769665229335506406309720504817118270789257901970850133091208268105008727872061452079811214284982352024242592410866717849963964778312869440093064311373504344495057290824286963094005864393573517161123912393594162998818137231028966876889358808041628116228579024321
private def d1462 : ℕ := 180990625259754731667580974956801241449810549396478967863949620968376807573783554343524896401468282261811838433013856880576207969624765583928591202715704501178061317911327069318151080037541126262685022728294730287163641103411122406569756505205012618998587944981289224291000815462281387011536846287952917784415534787736301827713427466668805487692446068692373240433996672734306299608075503297039676322667434012555587782664175613289451315023943911340261605959511334332365475171723346088530040548300809081622626039396417216981102722350144780438487382718914650640765629761358039963936326646275674300333841089310681805150530175719327280164204577671828546341539368582049617051944862857694394721317242346640683492912465009530338447175450277396590998381118616595884889193275978807848056566686958996068871472629534100694978527630347487584890587488198108139146837675022100618471574320557184009622325041689433724018182940321446671900050099789620370186140706559426012293719039291657672508220130487173535698937418227200252664082231834282319311188426877038299868067880523933540207876937109954431609844917770506487254735823896712079994049299544309909958654962417210344315420481691459610059860938621715740323120296833415322376868794623114994585825212746541739967118208784668453028657160982454750868262774546480938367486626558016697525417564438215273510248895183952436582102387754050946984980277743046146729319461310998404717875229579361087027649122085089526286070147100137475287864278016484454588781233763752221887548323506956169670276215835592341209651065227818515469639060658525330634991701118537874633025475101144572915096331427927217703254483325609355563463317428382490450469564608898832832512591497397203613859504550528661552128006726786381935783389263981049545982692592149665493198186445021772725499421398928220110873327272303946858178287519865321863692927730994967741843008716932022313914043662978574481177625477280581679885651865415091511446205023139599226515733853942412888667874425757294969570271883987168730079561862608263082133668985529104186015931667282431720624250832060802695442661901886961999144036359709307815927761902820690104836681585706388491743359691228203181797958123326466012663482646641749674142063241648243819684287472388457086919459069501801542211732253417088555770969832606704594120213225832494040345774957843233008471291985516741978471333599676204887226958897539374807357364801667310987598445145774710597831693376673039011311966078275288804556245791153440934308488274680920624566230927940077137624553290480769334566962969906625142294305663870494095887171904533151448865347917236537209287738949320589153076645945849994093564205842536237035123601656403344675500322899280514847370743376688560203673317795719986809071591235010999125284476442136632781069621945366800957187013479181407802049773340513094063537402108353247775292020800539614100763374208933162831061436123706475092108882467101204069969556926535366384866796521900311692748275076875436030995636654383439597633271341180157885626157723637525027035244782293355225872500445482531808296412739985574849046059862000472753386053790441489252717883324752285747218099179844449054841014781323075969068450421343077310268167606729976896914000165308139948546412263913851557027643403588428039299234557380085810048966213816063631897580961182366556564780705232581795216440831335890883491670779270006879679693218689819362639392719328046150615843243949683492026636214141650680364890171976296017802780765455792232396821709496365861741067968942134202043040510194031817472834971716615949770114994765060375225375443646454566313664853891636652326617054759151097764581735728554817452592944506535636385685856763884286641436814888317897860515164815189279790944103497773048952353
private def d1463 : ℕ := 21671730383454339396493155951509094009502141221163559743351056933335163649072431733186479533547787214733151079672105282142092532865213787541397669694752533905090377826774894381776803653718795753206846370423223376766150057511027544834056153489238366244482835696327682054795696595816127485313516382227588979205191134701910617648914617184216373630115882693519586826630098693638289892569633518105921977860962741706696288772712949124027999756252027946303869447315035566909475074676532990461032081579143762277704740079836087796847543418123717495283883035350538992431919022431550944884045598333839425425619821053618095470614695197800419295711960279905436516417259485834904237162581499915215961299362204905024958024616632282671346623609114483868367318460887800292355911926412515921726180814013347910470198789595042619954924213229701287312411083186865641679502975206402981893736990135111777234345697428070285644677236461489914162517032261810751076732645376519646001311969849760705665149509367632437759022414938285089495758115501971401563700181690611776033627903076959905366066175837177533892586161736530395281985597022731071854668654025938812112133885857258249598332198124022824023975926274656253317149912642595752657295626143270418374374060175913022385977034546973549067368430319331796358199922034329615782522148603902252571013192961083288038134910759167929347014895499758494211674404977924327594046678151818376972113308027612842444258085617935625105252458899752199351500875475872460685620254122746664630910583526009734512207000097771611881501416729257344506192454953981331452150671543272085473404818870133397000042387352241338251029134034101259869865824356197472563484460451256227261519770009087331225846847987188387208958342956181958247160938584207720833999188991913073308711987538785006612395596553880606479207083094622892373901905323736798550310716777375357495670933351651356943401341547565872921733361429237714396691791615789789226971354707728274408854481526315943039908536705502168125847612582125016129762015252973191008478388526430213698789480938697253899880959609059741914365072293338242330748976584566387304516475514529206796377139768569679656270385349963686281599426782676078931889455920687389374321185248587729661078685821258953839637131686501471761183591051989432343832735400448643762562719994054585556071997281402728121937361107585413499416315832665191694919184210631238159044087874399931033773352753396202611301315564004702392784925922244364582576138226621029068741708645416148197920248775559962976917588315512815316984459346333484553544658819213894386284003918473194687051757440291139784599866626354928352907945769144634329868373365044699993340564810653242782895258532628192694568000225284127606021489724623217792980827514929398666698321922244902079568366864614808328739180665322584584509772369668322054294795552619467202091062871478816018548357758835378828595527464642735561010534285705623751963808867322327300652920663510754196624759134239248360100813346486290071860416931219429445692427681287339743677351449542500135284818269246804626367499671886995492774235650103748393512767943123361957508466518635079115583322063716331897750280075536389426795824723066168980813607732235639913613172839264848672003686868462554734225999714982021298250144035415020656883647815040078350202298868209481432341143289608377514635455971619982748156362687702232826926323513602173920035345665598484742966472062750320287566502535521561136788676565747276955008954073251005515456626603765705160703341126305075057913696533616953277297890264555558359501203874716144566660635732370399883202269692186776501333441248776815879822248948069219511027150890806855572132298153597640392917687096172701421493159824235789073600601828855233465461149220743831779006437734909862324797779458881236851917301811538458889436212807952972714886697736094653447902694079252980271193832851333756936033764995886529672497
private def d1464 : ℕ := 5567368583936626312583282179563650867254521521124125462610325759597578147938624373321698170411599692105865530394488955151019446050917750825001906368122706249036567976237928273063664848297910437012146098652245520794930337491836934565463606862325426920518031979935196077022547706665680191313830629970487400542674058270077758803135040074877918899031097946698726856931291037457777583001411184345120722791099671485590929496697354456521877749183082750251198002761937662296550858513615096943247397254397492592270394543057478845568243256225544584365479512107129182758066826146215097307733690145053747562275190583116857529482492705609641604570215782216908912764258196124170642360262321133145809239309654757020864812077630795630762536625286724256154075060059543833024956898120059794288703829468918258667572535408841441146469547326927901160631506957409412661894830858530933223534401726038920173788900394884035203928511734744210050534631911607227908177017678331983330112659732240364255722227004295014539975194873094258101446710803115884854933675422700469709871714380030577559114487896216639700672456689171093754688072322686037877681574611631689384537126769321062924747287375032638429849804345748211186181963222298834295514862390927299461601997173951638775263906719585262027697355373441597410086973084821111813910766067685588500499690847431225220062422267614379470763788356281916892049246561433988752894556923254824272800654769740175881028933324048480963790867446579162746124049071146470282698375580127202603963070843728054620171247330962929973807418539884122174551327831230461000258134308671156777506960530609858849114505901570029351343612550094302655864267354028619137870003409708056720383645336589839481326790571678207921438453917857622001769379475056512421248066550499749044520857974599139285202946639328162337930901133880445709356759222984604129007108703544180774946542909294878785568943601629602189066503412593248230366557370567201778422570876251849170420053474052383555223844893697566840659513211313374057765397473157172288360317779085371778390041581317871289601750027653024954539471200973605157341571305658612396260742887633597288184637239104151861898842239278348982935755004695756946439203509505979137555273615996138812715834228769592967023608024223063235743669963974075894057259402154443091904783296576882890826323181999260421454965167932150314357367923653292510159330879893245754176619271075412800344865654878861998575186609963769206245677154797325844848787125359577176273260411572433484902439828975015035629263604322061370260984474365484298572522346811307573284878515727644747883183996197302819262090543866416587526088146371940344235408205846290502547654874709308728389867577885372101174646278109166675347670075647910060178966601669520303070737504673743684084178536519512316924746465945176258420462539053527652377360538849136571615566210616849269197466943348059847044486982828767423471612975500304971481012908904665114241703433652749968305321322072202941477776986984203290900056378867574902271809757316163760735101365393616281171171802648970173011126664487240129262355284687761467262776627620992859246702122926112312279571008663613246183389760878707196328222059768820489713118948030167874517861887055706760010875002768094633568454719933443942618495822631112708121430030094998166992018055137044475050315966296813797669209591026385194113102085053307497006228500098213522429481584639215090639636777630521916965269464971864427940182970892579115562997969460701144218137631435591123770645343270504727187597695332213944359688831365579578750397774508345336029322686377046205441208263713984847957700601435571051514568974981325063337741231183077943434383488792672283262998180596211544452637392950460704227878850946138012179307686488627906744041541387660197146614314591940633772384522096610361454796560874772555986720849248858765705059298869919991217094479516879029564970649043397308813273714563354603490611628714845063434214304763173502069589651201106163259012605593582872532035442119934747591680163227049722636907640058553459827451642208969937492313382347873459489557019944133680182997236302177846352447172398258457252823162848596489811121432650399154296961419522524982853680025200676482628683298446597812587292768742756349473
private def d1465 : ℕ := 2084710399963732315572115231323309197586092757229973932958791694419204626840886933732793567206515270066116940065822004746949263068836413841451708787304866935493492034859687733750684469983202319711416541985557387266534260241641901290593751271411684478687116737647647208757375317251954682874454338815024454278697091449959589601826316345731809709571489122982242650858765738601556712962390359414739282228398418388606726733694295300141533096531872929437660233680600053542469310880624326446429006948385756243490981333094063108088143402808304021946434610455154855737494401905651640443676831335276425057613146998786392111063678547337459260846205379229471170324142627314922810688016972582639073826858097612123050859354359517919880165921453688634557636746003690087796382335230741945196961848680499334911182355501503582315756573507013740555053332907020226113751346743110545934240059864419997896891280069992970220639994067073908560524889207779252568592131721428021700778046593402887444109302327118450514798178259796815787769913654928348448965328608629995313638341596780782776629384176008746833855794525294728071482613908410941852290872909289866936654026491308671776191062978717768692517429419453479300811731264829707523549088448021191135220720033598861159042214474791785615963923959516808808031283601093442528933158162587122279800366652785803695539358046166818816181202427386904722631882276307588584093580014209484401872390668933943188495697152534592058341416561196097945704090484239531162571155879664087044127076221656874390202199965684320358210101208052944284136428739414592862463745284147487505372956505839968945441806740540205428415464986590930406198305583819118475263982875661510487454996410091820508679698241681955845438688540166725365289836066595829524684724281551880716412696497367917111811621651694693868916834231453768454709613210840164150429540410076972293614275749194073110409595634283278929714372069893887784493959081699531341548090342946201293830206601344339024068522537723233396741802797080173444078153777704935205876350645439633472183541959970901292485762542300853600114237340621367527976332431145963104678166395208064740011132341835932647868091021472361979068721049750863241030804230636586016089825958775712177892234081500664950652717507533914984492842982333802239184204146000193880326606871110312370136229745263444571873944329973159293141166094338186458598528340051955921619116501856973662888648493876317434454177140523712772080742854414973801858973689915644205548872967351946816708765718273097317233723174438621284730974786584540536341325902446790282592526105148230745042846759812860697647208015759547288716449421892260155539571925029674803734179712152256789707081114603229869391596708958767007715382997969987621431863883650261653542527292350321716850516607890686674460291942425435124790895454087211912490233129456556306567285064273707484087767260198583291049420852900642897799215553456287641923800916905382747168722879816399809058280204519442961889180559664145838173039927007615956530045868331358975309520730263774036152802076965163425475129874316372202645613395001286379805800040618512625767555283320306071105442367176137095927122261131218495830011271161565980153872949960667590818100563483806580465379406469643897501891733120378729562890259617528968146969398811024643671340877150020448080726305703627803136611211804886791841879782053425310597001882645175700476761240696620243886793680351266120294618875003015554154022694946887682807515016588433986966933270881651521974779303760397725855299985115370691109948268329170176129626016583434791636244785270858447757506802090146835747973554227884403306820309329749807893868732475946589149905549219042042472826087433069800586486691629676411308964323724514914382297729565192644976344732897703856270694681959424666600374600214059437299451613531235144147493040929324273596521140109454471552847668969519375757597260093684751445166982737678408185186072942063602750883278997088122795605912985610245694751950332550569817042046709741991829311377976766683546763972281874386515708259045201525175150680417563107381777230644275550298237808749967734783837635824617710863662961624431970418371767912614038388900328152159804133447947722082312151848454088987391895762941285680431247526704979626921796565973309173876220696933726917013684155948543206426368351806936659918019007451960360976417381789585322347879910101991057341193668338182485582163286069753736394086017384207846871866500196120836486958209849915297
private def d1466 : ℕ := 20152590861563782429271266717754614843733993187921462847133322858450959207217831874541915656204925369731635479174658786253706609536697201650418655446756062178747487843389452994192840063866285634199280224152835851261581788156196701416838408896678088767020583080262894889948707925660386736996183666416981545763457571294876699870941884120546095811053596672710566057557526413894828806353865550934244940725306493450592208592002110433217939696686356390318582849343954757548878048060452598087294171592702101214325994954466060305303794213486330397726021626916322301158389235919629092213984197839897597850037973438753758598403487574842577579918982872005306346091087545526380495403816948258174640304382080912688543050543615924316894686913657758431003756206900146087419409136190346181904559885313376696095136603721493556856668095842323876843119876856957852774816647375785357029841814734292369298490168708760944053382063055357015771324525971955053744561640314325463771066685830204560662160446608749731524851282045925130193408920439252781511351956979905210239552580356295201620987587743242547737000699469193360947611578438134365260609820808697567879868036568555056676523719558096064554109407008486902864386955478158653211603928964335855953036095925892679358765039690470931573495646962002428958200123907718311800030843878020786699763224978562741658931616604054153833863955229616038726369131692705535445931967480438203300231322026215804440092055706251080870474263121373425939116546632584160974926581638107643211014883552098531156755367922311472167219425436786626726647784032883375590303046049798581744689600954713688754689342553474603392368607266882927352074527072130331439226028689140536102867735458182445851128513444835496381301967288966050343754389806444672931405499051225791034198868711663539472205922338695998337894731467261209121111660107870288585214763583637198112522991219427768014158039778500335872339280129673427570688717947378044617246567478929788339841427315383920315833879338248846992753767722164840257602074788127916903766361536225950843997536151727320460022472464637055191872602932510676526813541161728243961073595331760548998000069348848012383570387299099186082785317194134299548990661192019913991642164566590045770654141789283253667318097219479643651594625567431629460468012356566685948514277146261664013373343078128007657118894706793706119779777513633704403122913886155943311990547345931215858513490631319611278032053842503769692445854231223196713159929123834274265186788173332909779987715841022439745990568981432616044558906951630008069931581483184791643056567360563349744016846913832777120362063633864734140789804354810348917107369212569513490011352484032777405273345482248697123199556224989251602731362172158425307019783019238940580824926698736765777239157120574776742384222785626295756151475671586523392636744239935249211024418907012020110492444371129794085397552257785487022691225608644138268196440203194125416539908772098330664655298061493290713966078251968785561320425692416587470329755257765644480405414384760898144956453491337291435960239772880431569241010781858691196561356342595352119134907467357821400311989612559785941780656926346568977445653090925858716067842471624451682921917076638491138794038704999311871576095880772170939848227137306235938826979208109003951474830366781168970454643464805711814477705090417124156208065671630217934032417500617414926259279538597467621406940246191121969994621489180978869558830922097896378728146115836395129481978063552665515066772834810938345080405344563765547076698408726486038965153025871418985145485416904312149079931031518723969454168052999618040567322575893923561718739258815094200744680001771861376886395642127583340334480721161359752997082290762352387905568186623220048875392783951619264409123684258365252531646156978405478195538436688758616609283755221700003931731175329591799489604176523134513101569707168308599166384850477259688939642887487710176692977585828113582881801034566144834470639155798986879670171715630006798118323987874111650815442758787711087251509088701703062091660255774912474449809044757177746728052113975255119931586386955603198168636562405027146347297780474962038267981464328232888177113437169500213451575949150574945475903565816929283455411670502625494998383358317628312179205580850988954054947251168533320623093412809106490359134359324055127035421255575422762939906660907820118784970902989148124013954487207228099426737875791106221466047039232139048911538221433436101355613901749990402756582843710260737299623834024697692691432358011849478922881878299068627119945038204515664485365185342796295049023488097216468534558206307689992355681837936669211102603666295389827680202901414465723002152555064948023153661004122859916889949385589492461145595119374192678983051646878030467158266846081413882472776378241623526840955040030446438200669441
private def d1467 : ℕ := 19871849495610633694829199846847833546577713842324556359269741334199287103508615347633454961582510453921540393910745066728991439205664779434667905076521090055966278718232131799642242826033463954197824823037221970793648108387738080654085162371880768976685777042330978576813687834446722109804079434694870382869027486264394788133639200633598773052578656920286730761650989565425303149554209460780724916881944401254955386447128499329610081439645280793773347024727841627507045569736891344297871980550535805665535746731542667241944304996416919950751993628553259010612372502751090240465183195718931493351446327841748521638154066268323756691605707821858870584543880249722312142624381355692123956208128002621907469283684193076666867887891862213220860846130581244242621723401125518831806971129688090548311758794888253016103189419190288023808913438422785217241423679444758037571550916011600402680838919872329100265835540783749335838393968016371534661102407833318867017347513794052834640226737685322949526790391058800113217881845899392271551370174096564452015006521317125264744851150717816574052137043470525973108636290404040628285528602140560505354845145468877813174345617416667826720727391347822313189646262606745740737062784778052253447597990631560986571160651877264171341206093527312999350300798867554335915620226720850282945057727822143472309828154036562640278554714099667182003305220549265533629058332752174583281117706226270693877930506266359624868475935227248091457451036254856453024557975761979268245717259514759283740769882241059572765499428630039886270161405396843847557632481064254780130113567780483073866007493274821798563892210244088112851820657689496637766916216805280224493741355081767758700680935546720784890970479878010115072880536890304261401622683354276510433886554629093158958004709680491836211212327117496302100470753280118746358733548396031648347355003978426645582513807087832277413237716242209463487098672313071254535507842092293262239807428635947816475931798808466397485317625156636226963672927220329317202879044152045858651009277190368586444868235066397277659568441244007043361203716955033817898618279077429340158773758830554720777682567079147440988681276222986415586155729289558087026271288545888174700086121486607796355647644623132221160710761543151671697992436749715290951296711565014422527049716581720224966394428801339237312686762631239864987636062272606560662434681641487745599222975136187898703745715299554823278357952916272230632102636071032649674753297359449626966607434236473435723979055060075714102686963868597537300074301000827737498654862627201308920878323568938302315832906151018304086596275086042032904763194533765088235114500102003639962469197293803727951057945082708127703766152336232698529455487521280142262449139792043494151686928527955069646063275328083937848175403140440116607116753412337804645263270951091308721047096947111582858536891463199082581580402714859533282092106394615611448542887556282925156884120788213933481815216300658231071462231810064417736452244056872625981710613894054365904994349717742807120781834544959697401043900262979622415117309010983594361911067158490800496508217877009305139684682749649983350075420674741024099165548575034524173711707575669554220675703899849705351700435581400349008081603633298756653741719208970452167918878470865033952418729937622592597600128128198120192521054498981531689380528725156305544472550853380053678890734333801776861911935529369679816309257051585661939388576911175884043332682784931513665175768228907487394035829476620416599545354186822784534346225056138923427612534238536356781758337030881549922690572645643674817109225918692465319238479243139474448732480229637377434657548004497276153154559456353878632240328529719166024510547568628204465333647850089723445331434132060604225660880443542583438642986201774728553957076040124323674568031967684574166730132145865791444459373089878525628408601420010810323551752143362029423595215758689686508580632889081543442881357028833058978848565179418515119902305971087755705143591156721253045715561618653963325081286173525041175067661261232278223287875141374499755546988332006596590744308509028796490070505686826684506289494340067132926137975330882168480547490043437904157779508043177917419841929369816815490646397880709278901871324705720571919700090080739910123447265996123194276434032571520350302392270080102347004778643302021288648266134691405465589708122344538600147484792509580688356447327599340311231335975418862922973539123259064567084114649066284034302852116225277378368495769623676283115210984150558820722014512301821536450866756742380393850328232794533943287316331161018284074632874918456820070148387739616736506596272488552580118413412837808553554507289205149261230576933849084352537366011553104539166470284349195352706314067673252924197672562858297010616640098905569525569000684136843902701290304241478534162623775040090596947447503342219954185094354281417666048861132375045929161965569693615005011990339241371887418392122146578085615099251801762045409662114558095064603787128442468207696403979333112894212414668913
private def d1468 : ℕ := 5824416664218168302725372997621983483978101138301682701927693599660858226573589310652896175443520570118938221052357524349109060922174744301620096882338000737979842501869675934101748905995221652843878192105370492952734094490055953538015237231231998075785995052645398304812700326179392569168064492695726550986178497049279298072917603599630425211373641712712076090043241620735584711236828174207244185681356324347973225947522131730121703653734253300671537023757804113166755503511839152895702603297214074179003176372140871109954905859453874791758139445298757346124487529424521276631324715255996998947980435442540107245877720216565562535646300837716777465981963745899756025803766832911396229394059875947487395747195773115656462368015141679405652457730085886007110220528887470712436111466040427060335558924350803224079227529132215627003588003621310100279036976559850831750767836500361722792732443284159460733394168707878086494423036230518772101019089881272985881444408983273985142985001640403057542726168196616449343583614966603459233817603483353143462999728295263285685899026314841047788641621682420092275650610083297745850634279600495391277910074172762104747275315771175243150745930196911396726109762689780000475413807151775800761140780725078070532783766149021480688406419731831106172020880342941706411772242440593481356084183619311397299327449339950454706204165141012505295070062389223364454423797767075901961728567504769575565490727950739302558302098775685511086438100132820709334963456827996880389327828727089893262839950558905025532656190542539060041334095294820141872320894290269718204081512968342442818801361499998629255558375146540602383860273979923327132249292149849877646985960226556947409006762554376471097554628081780079662971048807817547222960613410123638438754638927166565960556397933532425486725624275676989228616603826604498074564682693054572391264262509142520864590964417680270627357327862204950220929847174475342241300482037324766802659335248300511798487526470309252801889430724507705622209636535031576796328791499754293648923664784554409232717940397391508686956651566279131098278364551500990161673883185728968769816049114774190936566378797062643156106750108227758811183062268111699566567632210096519050725824842487226817878987865503711357328173930365346352802511348590430646661823044105092981806537665214077026943333906431897493420648544966052685360830512785618663230231425560441880404434809478994133526982459693818381789293000835036038875589991952226084413596898077063133488628437607855667622990992447819534250951001803494795912170064820082390207921889006594396238260156386389435846697983829428486406285097392763883240089310079173683788120312774376909411686428883281075815505814623817763598169896448298660855098345551088012069090301197351694590581598985005010738313442867695093435743036773169011582674919210280747818134062297615547866023916136545863902619971528458324147254317238722728919616877272203459575117366518750180885689892846176267979352563945681140949441149068725512124348099238597093496651783926944133188178528363084159512331367103298401493430676937394352176280062455026742825970881742411580045403393277561277190042295474097040087706972327468760584541511204472598038608452993451211750248592626653245771112295740881059084601170950770358048967983884135932538363770726423642634108962725471338638856373608751651814645546732319496577006148279650701323020492876467421039896724202045866645260425048298402822332274002641833593666392144145784763744052486408892988987173724364622436269687810137519726295873986574805847509137788153321577629285477870044132134509222768414576682762986716007791262962058963035418402585585092249298115605619530387166128816708576010314178006994124770435792012894067628677344673087672421235800712653562768016323711614155136392185982136098787547974668129710418774803034587621352950569812072108755712789424036296382464120742895111044435537948283187537237917087353490560482222611759137777569590732355386326521255813812444006825674882906085427471479339200714540052428679194671520935236606117595017017034335114207108857490390656985390510692587967240888353705283320110255762514249621869586208453367647473751751963310587124036988374568079984064452590914469384886216065578114869450222709669117153872702371903275600149551822340940083082153598303225135688093949369337507230560900229396506898195007556637918293297138191308471978204985735169548641101219272312401292903172261524938428201241890427818863796116242016759991272845310615809182346491794908290882111863289950035596517890387410041769457172230401999318563230320281674700839831063826237690713063507487754499703286961188112815801919144207227960730869822267046447259065022329325967997149274972615058832250867479426136616274082112185760798277920922429245997760921399244728197000065259885943758964824512801152469369970227569588188943185179813504847063112735374020479545396777121059895685359683305344075069123464188470045308691700622288453300091022908438786295619938498196888025924202021512548760176348290949575712151835592287820976824598804760044466048488451424978911912433428485527864804084459672411429530776932812580766858920623081691940771841855302260397113771583036424317072869954347764038692271833035821526356885984069328607510010129122690123903010691242166037701807311813723801338742494756751112997060185676043577511668833675952172618811077521068895325407912325841818594146225511537629252193717192279794420172717682834523204231983551723013358123985111038786338461670052846874065726165599169531060170621793267402003623551464417
private def d1469 : ℕ := 7717105974527448534038140674450453838918057156673718774674681584560242763273174688024641481960082135986528813605284451953818259547653136658140519770169765988586560722931632563456590903182943912635720418932480031499563491918726843433146203696814414871493316416737672833132392712058009572692921674902866949318919442833869466270888357433045590590085528950374357095290407049825032702852368814989608244150554819550726368748802891126150473537022744747365275334352632528421328598722161615638191077138256032342136455750944402864590110432122420292634505274227940750260548299817663212837980893670707745518132803863161653897132758735898371403158026749924430205937513576525589242588576407779972170997048804354144903442619582122172765939486171094620802660325274552759435665393292525530884204466063206495790171148959544491237458191364054876968575654085423124584833825377019609574664624808847140105512585582350812515126684099949730438475170055706174010805368168977960315128698618861402939370840683474366339213636078432519241179253711703130149270772733814769940745140242643261902640908993943314762142319853359052756425873233577269068775138176192286453592316631280786017534038996960327867792035378846545083820869956226379397590142171670492313537027969459731112662349730211243865580678717116329953092385110651148828187300840643721721397391265424742593049596240312755536063150415303668981427949130830559605470320096061905036053029504967381031132240373147715279079231733886987213905145442509683770341728417586191036976590351258528733440576967353314392374362407462355026856123831211380063806387063036058655251271801404697989644233096325478267214410329145969135027040382973067385750112088233783983835430816623721353810592615412507632841276649062448314838140765708558142338429008532813638797613965152754546080172365724971907833392270590540206005802519647180857065561701651414407955760383284804148689810527461523597534917060677063722961738662511091384174289071077407288329368352234921136940324068569383594022249701351246724170286603075910162093534879468485041159822557043100450085751511359482496256084968154570520414120963198785593233441634094652161332849991133177078087904676958211301571650092030631113524130473055706170655536709212812931455798297788364227228176854184759085437765597697433630673913212091518180102133770684007141116202626192682744150922886008450603133460359253283384361411854786611470006160063455886306201156394894220237142824607925608152732443928601413618039553371798395932329406324301597448793756519634253236609830348989491204609274053225875866084602094557255649798752146241254041173316928633412256888666873243693917371557753883803059512046664740212570749157550421578128292950753823886076193147252731343154206387954944656731912941804340997669314496868347111881885579052670966964820209142048361806581287573612979730587141781280947175153257946618678321075981471529800713823675688178410397552270324857179805491827013810511598058624747494098991331704339919608129595742736393714960159865970516703358619638559879267821895921226464521390142241650489099227362269709793862959993417620444709991090912170803125355820307887017542963676011377363840173336888585592031380651765398437413498452303357991703700578176394619374021065235897822829155260499296759272873345315627291393962291376211325418924333914162534357070779040757771407850256473957656420540173316468800766059035026923488361904405551321904093923911681138645899584265854339814346318747676229368527518695928298627642994312212969673842857984983196790332517375284353357315629885110312225387385791128033651526664753228334977550106484615363713765262778191447572749988864478408995758629614206991438125089211190980464446400208351888704786499833866620751514201175148534788606542062473561480890829782372439353994243372704383658179481432496075043227108702094122299566952134893158543885816050646396627808685662811906252679330812361698897745040952943503420330055069991969020670525301912331183681292067905888521736450934881105121589010024381061886233741628325095337455185377722619907336089837422965107549986210054763191873053413873244010645372386065509439116738247909516876680706350094839992656834832650390253672670229751301827102928839229343227750171307270397102435066554617225642132742217311406389404832419680353112849764167577575074346298569667882708105200383650073476162142169556712681067748131359771881921398269657047992017249586865826937570466967179849917706949617463680294430525003846096146157799055168641526752090637669019555796031963115508929330908554746563156649857988556177223302040645849928434734128102245277057547822225038921481533864467567561121772614349421504761639938420055635861541666517449488144552732286114309506531064722317142929195088567825620032531080215970485238928331198822163165877381875584564341003034782133192976168298394105260688603930509287844595333220177562930652760803879899147736419694111824449893502262844267454732110885564903660661488468417858218953568351714579512998558274191293165645634361049241590295637937918111855852181329972052028542953405548746805317740029066332280891623955446660063779655868015420640686015118439450316573994860141827741121924568632009580758014981039014552127567196682198321534595284056155519732237903957663272101863762223662753363408799684314387064550632429708178887463793013254360185532473823013004718244012929284917292749000503571961413620713679627268123045184086437999440476879935716008132866730896748894406967844549139798304963590548125570921441101289886650101997202189908564326954763033121757166101114031989325674221728352804431376917789436620425261161351009602018437197688585683435776726301676648422479881643467195448111652205586414365747540358587794693353295617041041144383615087400626922759283671512064093660146383962256323679836218483257702710713445601686179178935918490409686378033404055169664874636222479601506942189081519421085547834944047151186918505246152373947959677371228032353635782859414031894730381132978775547054837373480682897306277390114032372222169659656208111855719243659113297
private def d1470 : ℕ := 680320657578061834941306684981802013457908111754945099796992241091178345438662973269573284297242872338923159669038310881931724773201535796613418577726872497579519266726399966534776259910065216567637703371727658118527027915693316131182438147341660310377869255834347054616396512191733181088005232128899379010369489591767717766039472779561365110145331051949863797350968429367344571574833313813669423799898114287677698401667561095491017537357674599205900244317164774479517151451984073454115177371724649214906385279353334749917059245979237836884468231129688319442516481494518295103600664518200160331821240783460590318131316077596507634384908641882300493635866557553231490227089612944596180473317244916565631735311140900251226548790720567427840151104647554722389783655314883041758496995008532632058926398758129053118861622095235731789627063228150158530036311126299552487359660242299195818165581488980025392674448866311414125247558943721522199575587866553085029967652699709345026528305946555287273778573924550729450109679338936596434169537973447432841068941770114005438350098297585378522770869105362284808786227983142607824897545911480261044357373583562910835276325031182726908342839372645870493191278405606273915317108091104936822527972957839832624011545689370264181875289641845077385848330758516320486282004056414995578564075386959043412060250845223802587419497521546865426863094994283909299888803825951620498928636336184868776356361077701244640382314656517486317880007004006880281304495456971219732812581239531605591807604744857779320199608383279523983606976636045959686078087282166816425783695774884011571555921510673550039470727502737794872214204096587203524852249598958752579494795711067805654893127110036582353637090914294595180573645110329270316906524074930010412955929717902741859951483719357563556963876824479736662991065088957740598565711525659169165369124304277610208544567751964886837493699689000962271242487248379825121050406602377622763198225866091903189110039962722736838135537606688150137585620660834076795064848205789187658688878086437768982398791031852495689942543740768271414202587566663787833026243892009983099656288087102581243335688444105492006439537979491956310268814021946773146126130438750335707143805370311091644811049457067057942025220017452811484398420910047824309594464198504261957655035769366388983930687081803802616493964232290328221764487424340955579910530398795384800742386923282722355105849799775387743299126417421644952936410076026014737896597311320834418311569318762700051451192815609070789364433201098736225338831799339026736919987851541367840929481693168987897343348233441176390437783494423929385276904495368775074126751628357693520099850718400049534428205044466536262271817449902022264592211360075327607642436568304240307059635645677068318899964920580504288158605080701464129397676755414500398597101834486635565675059386657624403104784558990999952996362132042115094397610126520638410438507559275811999157088606881939412976395889373526949896263015488712774597421563080734521120316049145375716875955192779728267194824546022238699700737960439674895914686063256043549853628513175876582441176560275535030328562096774619467394489626514111458220124590408863602718175477869040099049929916064665848802708489752150768822154007553323053421418550227117493973293168236274046214813544510561526451510031803478073054342911396825785013222559950102201568596793337129621847877503318949831862750303946530156872309580474861326113585555372632964776852882796985972844660643056589327200741650421634543239608836750581640985823043763360580583147188548838230315820223431919198741027225886736119460215875371938701808692841367314850975273207610051780709061326592414372929007509702563758593504039198872396114775574783472079188253248021297644787022249452591429442756884637387998611275737321110062693228891664783475404599012749742243280239252438447824751001156913342151871445630974971665350968544507749589500280901689085937417317811662318386742511776790206125489166331371564844940162334844127894593071932538945773387118534105967298240639742178788970219129496321239732546972031183951166511644491674351655859946847631585656782865831148982347491962350474423593786829832978290883077781085181756151410624510675828195797624185105920448025254140324599894013677166734715339731901038123567113318271732267564997698903166465665846353590604982259581489048734993764464578420377894559151031726682285669478422181877325369761418859499734465987083689031813138357543667932051133281138998887135702757813679099163610022609106677737431365681431922439296693964367042523935729150745725514769690386824311753444872792903016658105736913431807887486036393851669927780528126422414870572446008584487931887948436198109353371200805848169499889481384979341291292113300794325833846667678350006139313936461834738016850935701777271180246456786434818168192777945395749560265063543738002729842145341683818175873189326953740139649104778092926341407553750284555776955482909908950808248204418063122348444288848118081197643199946419720428526195426905423961470819122492202432177393368097752923989132176922088392948861299608380626162232863477836110241061520906256240376688192594513803178667184887372288011822768102577990834550302403150671255927453844039563062754627706254344461698796161721922410174514214021409903409052418790158826140723591322786745099870628654766637951308276802211297274171681778910688138994690373930653098348448837218234171238596044219154407815946997134772862960914514393546197668473630735300373513110431111579714049462832003820746193449613314264730060496868498453585440962463766903511802701027706861871810610136186626430270228499855066051817795288605078547463070242106513841115696664245906334951820947055627245964258909508523971668754027763307401183310267505556479292811654320735887396921923131988976625831291467644074117434326756966629411751695276355733264572940724153604027102699046852331711201893496264494219662811006671909265644690846839342220741574678174899205862075153470475864806924678634417406082018781739141967195427457013708772834959084906173317525936091681942728281753075061185016425425072529078156558943423218416248857063646794594655053367448630038654728852847991817675260855230704763419217357332362456296548605652451702007899342907323799557644362398592526323700775306420213566824403138388769558163583546348991639818053871050218801299620063256968733320177313137822777917580748335632901969
private def tr1440 : List (ℕ × ℕ × ℕ) := [(241,d1440,2164717588657821008126449882150576041411526798305506706109260661349514996295683595216956288940113065671308526906780037616755599972258142677105968320815333816277410999603388609116650984455457438008405763910827098383922057785986969834875366561866296733028179353095975576437778614799463851983523834010576723638468223295963352319603664389602243625629933910872072206182692671968821613011285406429128917603332201799813679085988856650552257135164636011108707345265454172465718660234931277995613217987946319142629123060262913605107218345510506710796450225477311225615741858064061030177831903304637037197429408637308992862427265681961252652561242468784645283375644520335650906313415174457813131780333610304132802517469248487448164704632748139638342034982697048139380309367170405096566201074303112455620081902181539045437636226063178937697470024715534525681346099721675595861879513984047681216802945848832211544473546216104277269441303105535750192041035642047284868131062159346638967380287833912376377328837954189285194993745469949143521967292586858880921053413381708188485188434024566968018941272893315103081095900507898629908871574126564154280678678479320280442929152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1440 : Link [11497] d1441 d1440 :=
  link_of_trace tr1440 (by decide +kernel)
private def tr1441 : List (ℕ × ℕ × ℕ) := [(249,d1441,736615131119835459708228429767747211430966766131536690523659576985801278203966917371437096650150508205170820863171283069835043069770368962994798378965476227266553164520493345950977613287076543156512196387995953876183512251684649733579356825927559192478866086790968293314699667195412543497751408757199698478315559481749534122925365150179573947568673101189691263846229061344422264750541230896848939763114630897220193284679502847228897594297913665725851812406606216860741560848949353837008890807656171406425778363480081768969686833824417575886853577246946878503255270857447557979691407564324722005891245254294056929551597185375190516121751154378693035714443516296715550575060884379622913108583001459752788111977620998635205104127984900613125874338514630595504569970169877660719207069713755526797692470575034795908207147765405148574636362422706736447878165877773229499492018058774018016343631631764527400768136826210917837026160403440351867616628964076531074637838331710466097389277144519709880877551251590307707623672953284538157186063009390924767002848512878412789461212944051884921508039646978660768173186316503202469234954997617432441666031100151744264928213339051794590372240937111150835073220608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1441 : Link [11503] d1442 d1441 :=
  link_of_trace tr1441 (by decide +kernel)
private def tr1442 : List (ℕ × ℕ × ℕ) := [(254,d1442,920196594922967454171761063949085311773207109117811852636862401477356045071886147318173682729274325383434189660554900522343858675646272856603896334833262461362089541909163936230255816715194586276886236980947501360511468324616932938936221456394221113540538741385997387369646257487528710779004731835528309533033357841325894144221012126450406057763626090168831737826910387477481945332797569082496085722537078441328894043235104638486889041950358913622860408942438681904411660473386914962676227842590111303822969595290291747277048980595538015490948201904596335046259679396915468888355099501909522277034285499732296780012868592962753534388028741187797692897122717874183678563603727774111697560445337153743444048082992455820641214442231088795784869773893596963644864796567610506967824096666947647758187852136580617749795451099260300156886961127063701839511654047047893357144216164905541995168044955922239275309181657946396122120301503584512038586616943325796458290031410496067362106131861609604967484910771436396495063584942947609278335928720329004342189622112637802089077592291124285454637127657043374669754476325070558768224350875484100996626483275070551244747380599666330588444861790516180939888036852856915264801260205375497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1442 : Link [11519] d1443 d1442 :=
  link_of_trace tr1442 (by decide +kernel)
private def tr1443 : List (ℕ × ℕ × ℕ) := [(267,d1443,386178942690956227238270722220304837953853811739495364733997679118381824568182153912828743185024735755206339492261280425761112034554280225585709248806878283406223673216510428837094218777731093115035085312259991940535433184886098527891897690028535467703311324706678873578286323515471423848853553654657171871105573256536020628276704730326160718491282373763215017769233988464011169747711873655836256744295510180749557173555804873212919836736356330420969799601982829496271414833907320010820793726203068486683373852991109286193804619079410855712784716768664999275312373722584723377998857355520419054525742776442695327881436343146962636969516221843618329328424341790788280686761605948472354124418590927814962010670371453036888071833492660776249741884811837727194572424577333591329833170462948021887236663424034143629382790167709471481958917233113803815428609914377674334890311143318327489009782394342173377884599999601955533200003026701918308968541020803268966043383608937320409272724330050062082726362994629033871470123589324154473157481031100608839357968044976072152805231807684120240869637826313325924703211256115736852447867007715429571810739454196511811704105459016370544710136584636287361549207220249441114305296730214896425239433136832561901647778263124157108633433970901100682936323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1443 : Link [11527] d1444 d1443 :=
  link_of_trace tr1443 (by decide +kernel)
private def tr1444 : List (ℕ × ℕ × ℕ) := [(275,d1444,137123406851195665795149713095486957035711071314960960575736944424384644901258935875067159850364024225663251413600053178428629828809490989961101601256542444884963337247464006748841855061167165514078220823199376463336536559076302480136062376095604931747818922262661465996547073290427282530720160696942774449795726844753090330066688603122115466410575673843859930381519965785938574628330703911415304733319185622119952970998595524308733497389176057038551027307236775654138705675839411916231624598607898441692248532583497046276767396272953776588759801773972357273450390254099478528353864568801167955395202345198844305502936332046323782395076585557689491540620398586449572073167992593717811218918698409057392117338745600061156418322181105143583210977821962882332281487363344274288219348036863463513529864057335889610674827091567421985344337940798388395468292950983660627200758477111166174053126762477102139418004585365800618149393867704403460497049675838144464176381728344797088896488838517558753081384931029001181262473207515474810371647656273603409948412186844492246582581534870735970796974861403749883468607932252426211129681224018808909033033152229150034006753737799932496499606900900710710513144901320333439270240883476899001239417146829338227339420074209765219251377729692455205626890257935587674639712039343009260450283520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1444 : Link [11549] d1445 d1444 :=
  link_of_trace tr1444 (by decide +kernel)
private def tr1445 : List (ℕ × ℕ × ℕ) := [(278,d1445,40058801182083071946503603581549677262833176367553501513490484653252120736567229889995363650342043350959936709130573747171862152135737311901689291489860612868510339813630133396867294399107433907018619573865896123918840185725374480759881593320017160433329067297258605872541085972342245983602633323048627063800804086769492685020911631589791918229254609998660888718434065707114443129599363433841684178752175985491693587481671364576714849142604200231524551621446887541943107746131463158949064508270026809050701411099712002618592002110950879184506214539128657512232593026767440775660826614411058675895107165835546262800889685422574787579718160686663261910235425346796234365805118727996169805800204785678975424727414583816971541915410240479088627009135139092535943526909620133732161668532427600274209644011459826599814691523198287263676017649692220041512689209271777467948051786534383162180988877795315884791408740435160695147874008160332168153228210290425511823036343039871195617991472849642073888450116448633380907403172865595570038580727158590915709367192338935355443121571730455398058510313891322583797070290911450403484311988438125389979496238805032773601823118456113678176243034161232275694081416751392399519510437960586380765492110499103367771332339435658687539782402039488921013286964345344061550724282813939804392924421263251828113429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1445 : Link [11551] d1446 d1445 :=
  link_of_trace tr1445 (by decide +kernel)
private def tr1446 : List (ℕ × ℕ × ℕ) := [(287,d1446,899861956062821357965291139413291770051250262970490099437328727359205035692363877757638580657238311352646783204966546419457211513220123128005144847289303587793371382423169787872231960393100020015418925900883934072944639217781806054697964172563964030069037643282040704394713890624169706899866778995801365927971400800636563771738323947979420235866549997100726810593864653582973170614936511801260613577333216727499569836962174429085605380669616239826670596809426153520221339535140728685602944760217264995002811297993917746980723874946075292963765912022878606685504548680111410268497191841365797733274379851921879252133004154341089084256782738299254902944753088296397501104046014553008931709254886522623567522799156272982231029475499862758913873277236689649089997170955007922946946281827120472801538154220426247261159644546289118142669937644772980892318214266456760486574749104889689325509572029060768087569126467713025202949945190892795610000264033778368349812695391975188051797622755508067399132683447472982503360858866545211937358188118991235728191589967308065480632372353373610348968367515065472207369607492028596349162934981873353583006062221892491551230098461696067274725151938720820169234587103685451524913595828980210009212144911069641362267118984973955007791408227591901254790466988474988424810540891817501517326783790734605128250815761556619582782967916652820321271976362000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1446 : Link [11579] d1447 d1446 :=
  link_of_trace tr1446 (by decide +kernel)
private def tr1447 : List (ℕ × ℕ × ℕ) := [(303,d1447,107972134037580161039781548142051661779532871070029403367933142041419948796421817518305946113709175377858245270980545877809358046851994724635613724365151310438259267022724780255577654907244423395264709937244389515616495203454734515351071399469441930354992971089495986061579695135800966887801803842948140366443091164831590605843488259743910158226812678610078274607125003307994549118055385542640784963831505472090948546736557541618924904666218819971718265481258977251739728399850376143373183347198952397868197853162205449348164404466898851584817570370496947015312687752085921033361558281714898522801594453442457298160271791454475955531035389293033810839102443260947820117453997459980874926316026161903350935592031690978448448741231412483524080308384941742165488380691500611875403927992018132975727787891163035550881250773467843220146618861863923091585586531424450476001195689506595749944857632365956599715646026081592348232038175610574616484793948868710942605771431235576088664510767487603582620468679761874426929138250373103127304201242386565861878166451258094620301751569940193015931044064158168524613221823324753637142729672090386965194870710461288668124529777330808667602093296151928909908500190597929875056814712401047068455634564969922372157450028341434478909691373607047240636729351451767365749601174880385450884545593382664722517512107418662443201423281254451716492133003754331638016608382694754584989718339865839309641261056693304037014967439650193410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1447 : Link [11587] d1448 d1447 :=
  link_of_trace tr1447 (by decide +kernel)
private def tr1448 : List (ℕ × ℕ × ℕ) := [(320,d1448,865189851938394608111478288286494533739080154555622141169261599916415129603759035534068757061230839005049922497464473937396756310122154996457120333353718969979098173520802328966016135117325881643077633776965820466917788090084530673077367710636944329119252475173538334171869594504991081475691043632765380899590866689968316160668389898980315442662802668713724129428163277131870657921580327761653216710691412737765026711873627500525275999962163980614013472851566248732532663553523480540631054040734145380762397160661945772083064619127068563951471165619851585343287302674107674511429555127275319058144245622353449575541554751528264129373281956326580675922253823979030242913787779818505048239764614285987290038685811825095565313382819182294629346533898642448155501805505441568285255295435755388733177701197625665595915885567885690828827403984257597016661021133984536543244395100040873872624445462671294452400123084512088645579611845605429809051785217805276079254705740555885331973949255527393117191887192422106603933815644665200439643309570286100784687525209073787521339191876932893162464042469985195138782582044233616480938367202438968054441045562867863155853416145921981644567705729449209508346718751779230819010466326965352058122401932435853319655091084498272433616633710302380664044505159306367523086798624331205825124781968465249823969230284925073100007312050919282901221794832730666085099500396209354320236266635205281383942939950329358018111354646750885959642659636469411068966385657862706123832107069284746730858344714879108441692635143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1448 : Link [11593] d1449 d1448 :=
  link_of_trace tr1448 (by decide +kernel)
private def tr1449 : List (ℕ × ℕ × ℕ) := [(334,d1449,24638453178104301361486936537986259932964858493931027845010002928467665851261329027761801490992632388036885885270269830931904737446111771237114832872297572254699254934515364922334254911192968180410550038720826603411300440328677583655073515353340161018970002856001555132335396200252072013473753973057109831056739900172081191236577110384481168571636387736404382392908893440456898818351045507227176090952272585962770272432253341487767464931285253159711979283767061019144619314206717030171336728699039982003622797551721121552050664094156501583818491244831456040028660780352180080630951564321980863403255139318810046154796342470785904114930628490676483488705192819140871606711146659792813583457457122105907111752544497418791412411766806424664714844685879619061923044828786486619703773645430935433267861641220170178394471285292940369418809442364437449026600119433658034349052564034834506613103212794878580452301834657752313522516634148004653330321022160519736283371151752899824246904252683828580172373936267307371723272197334670334765853916005040380247547856223321307551697550039200238416109019646328349856491284758386632798679236334332397154502584926719932953454950679616426799914661903282224135283873358704940564531135609137056650623293745880622207917270204116734935749261887372165101497059686478170527396027981664506309858804940408918790284856988590765706304748916907358836333101138578003152846616417221708702138000526725869333108380092568990701178119424576808216075916578439208094736103360390001599545699581493930549916742060213677760101788676785756068737194784089221069274052548075060688591404988471773757450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1449 : Link [11597] d1450 d1449 :=
  link_of_trace tr1449 (by decide +kernel)
private def tr1450 : List (ℕ × ℕ × ℕ) := [(347,d1450,10580515707392136003766614268259397828385546129062006145791980542737215851367798209484194397403483053733070573609891652503740080210681150278329825359218881286827432225787526269777632935743074762141175384754352644272257837937219801593885223875349673553162971996793286633128417364936163996261667841571664941557006785440148653519699556783285223600667564393465100076119333142219913493505955853116978404919737015851389909342728845767194648253543375898852137489117087735769784847702019923906083930484021376275335505517150829997232459765537493613614362531114315581427733760860877468549824348327162982114554657581750551948802366553528710429689365696369728199769341610579691368686615937654910144152120273041569979331065628395982934610682003535465338292850876001498929138762413555804043824847848164418672930852566107301708586197830406198118555472868463529600571629081970328020377661276665237722095203465080877794249298540146210703799621419082087141119857539392952314519809736726255720042460461114766258034664002544208956143672686106795567938996579262416255094948899294713088115320670310443160157338060581857258631452238530372671255223113064640345431548082251326586962728478847441236965172709787608575992218855128493853687381554908372901646151672845245209625977128010872433951267812303971460714175177228476728930238184188487529090587280314292762083529796221057346209747792049878236365552957465750889646099365277232923035943531088762223131555073302205715943397447272057701439021528151533464229340037177971061870397493141917155490332771743261530272031812010108624923298026570737514618813912027514492708607491200206429342576040279084766945954746142367672922379443309946290803192233995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1450 : Link [11617] d1451 d1450 :=
  link_of_trace tr1450 (by decide +kernel)
private def tr1451 : List (ℕ × ℕ × ℕ) := [(363,d1451,1272968310178989425085680284603408676434420248979228477604486104787112988102706186822314104068159582874959906015557483178923317252178711958762606388106386330454263459529636204225088551437329951580755456100585186797880388075634787429075598932312046507633207865617495781281047354233819993913600016244907758725778725051275643805238175931019683570567199066786630208314151985855517766900323720672057203888754441677060791951276045741386205729100023999374105720137020228008857082775576399937445162767037921375197104770711649142587561359111972055169079532969427709869124935738257060340759096989522183605650721625102626750947884307057591429238296668236365709771665285626226669543967284474128634821485237605781407428007095383692834664337789916118687631300188761397337914794088514286314635612608852489621260951909235472848538364841407366226547710628023393798365575315024661025411857649070868391367653810021963842534289570947985837605827210865754538851011020090654488068900365375096205160784402221244458711581612999284947769020127145077469102139158636736305210415158361868426443514576872661062318278842667790017900380480972276215745433441110761385768751489872243991103713819527852203026213527046203090570726956058731292865239853700495706404333766519090606345753239262502956563323705041322374352983296131029549280123372605156270474441696867678940403217303744308627320601266207500782426805726967044591492467913083629968484898211180534710289285074801815146071244667235911174775193445590602003139115460111260226618136502142406597824711073274934876788258088272770633591843155981297534738173193347404199412296043246538514194994748226652425706983461769668657299882918294884011628550876439666851188277645772513066029188012070174184865265329664824736810987970545909760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1451 : Link [11621] d1452 d1451 :=
  link_of_trace tr1451 (by decide +kernel)
private def tr1452 : List (ℕ × ℕ × ℕ) := [(381,d1452,633075798553067972693386942918965308049273253951408961251321808854611803725831627861714105169990434044810287461110670697808762625764561425203792241432525591454506256504208854340413530688785990056446205155215442421476037046940943579073140628160073129423332510318000032232795652682834487936704132136050601446100274559856567261349151750103964365197024406424823657153516548486507344971547620638778125042261968156786671404865887592533899951118832491886054411191631286896833070324211471595921648902413158858068158711871491654767661439371374765319584107372629630190157571751721872295070356861426510329466724017508051328105527023913454577373587125934774842861710816972361890447425663733470374062642146784169902991319742933089163445015874052378438409980663836358176464397713136694089760397275182997210139018432488502517871013897449383941146569730471047768140977876413567352197778043066366033470727037402739071608729041448785702178346102984923338614103315794261190452197327115998838978479700700665732074626995951699544059976655688581997555083578514025299125172989645682816960288495697017607420979274814799801553528204616655184982916069185351552573935570718809185744838069169406791812832181617748544986109081815227676905423350687390217734368761963389339035561880196597865307310359977562970632958163495457070663146540536287853964228149613821655867227247896495027049680708046053041686119130253907435494783079957149862008226612373732685329078437451900549866129367340397842401304331684926802099173008926630669749741755818338458369097335201077625388152725749024787535162644224589887220587469503270076845541149933548050393219517197068400021363059827829400472574238182257190271953135785920605428210086297671631189820947317800060747346627525263811243192516563430304351152888800303947434390794505396742032640399754081716807769229106199149863920298557450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1452 : Link [11633] d1453 d1452 :=
  link_of_trace tr1452 (by decide +kernel)
private def tr1453 : List (ℕ × ℕ × ℕ) := [(403,d1453,6311413001470027440645713906005910034131025776718485386923694081049435751338160259694223608052324302576871418419555784020547567704265937674907305118517792669844843107303208851862814000277333220068838012075293810101620751926861435277155283111816270936593209525393062805668441500666186449661862327470274826882856796563417627195181007617220425636709652572782427285424184125208155832000413455350293937104593346394011030955231826533805759213072064502915590378880709756139145312880988641987404463334020901180916878904654260933928729121631439208448544397360471169527998295218974421884071825690816533483387116167629890533342904093147307679886778645618348306774412685233386960301339331146626685551949318655770338372427434213737192542746053319199166809776340819894793247279204751578514199830765810822087389071906958460882907114685243652848094398751382837398751046446072710311214080085010895697187330151810139936695686070965811354649151131855621817705654159785260191607417769953733640934497058685971875999551866329052372153303114370782163768240027683913316904049452861615476832917975634092283102173334453122229366286483525868533593536175694084534177959352709120959820254264817001526065829169512751507536742033242412216625481102927485364901504284947941709600980480466786105520474381391932185110856196595635476039875995622348416226003714089210924416469291716853482457676364626406875761835176093886964335581906293184545383798193046329558429170896630046770621496613208333859702405113581203967623676339848646344173035155045305351919966289923857677648716835162161986726377067428191769639310940597232880575449934049443068415796508607663929195846487450356993451085226720490278259625660636367048024831218089286232087119155970782057854856235666130410204458837574312417657002090596867213338955398782196900960752772933314899783611261881091439175340095918072656249972461928657398328088660572663304952704277946331392690636622236473450600433790956626953493048655874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1453 : Link [11657] d1454 d1453 :=
  link_of_trace tr1453 (by decide +kernel)
private def tr1454 : List (ℕ × ℕ × ℕ) := [(423,d1454,14413298688415245729420295758213008119503459075136307593939034971969380855609217450123866838839837803041999738040091356115397116419481733953277536238838539390576062515997258294983344294856317498220667227176144580944141679231725087596719454881999598705155174060325119596021474923838173332934909101237804641183720585398777076864665679974242888761505997023245181383323189622097798302798064126396188496569178047428379060734434685742285589209773315267631073076558482235102656510352220821086190199915740456473300024050593706387869322629211950534848235867055077038430778921322572664966827694871689682276523284501808223073007238132207324385626930876983947064684753761396643231325069907447016331212573564362933428180836538853081758796094465764296773980040307508780507244493018690680723843773610474177604897309439886959223712405999028436888906837591127022150369988001047288038679469218793998278026926232990977343418674354439973285329958028921748525515492106725650750945981887278107496901631438870103609234230091209488683441499675413366585452294722851901104292143891981024332549239392507511534535979267930415591603726028712663618641609372731848848615468100429053175432369474168608341782104240806275509807214949900058228959186817584552451660275822308441483719289654205786243351454859833840859906717881713067272787339133570810104339200647365454479727130598266702362299260421880401768685523561685785325784090535090943886965669404364246453470650413482025637820664233942990478606863260092657759108411642921435647267626563616741396744325598269257266435797642765256764306615402221538916761965142286865445706621894700819433102044989483504907990571766354892066595154237077778656425678259242416012429059025598036884181479703983859725396631710986905568853873004816019199535459092197736880728906423563406793295565430023677129308010243970748696442757190037815768296409899299607111071434840764046971217198254233052212165368824162986989942254094378676859552106655174520926545812014013691648281811062542331135593358311578728282797081122906481899017301336349147136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1454 : Link [11677] d1455 d1454 :=
  link_of_trace tr1454 (by decide +kernel)
private def tr1455 : List (ℕ × ℕ × ℕ) := [(442,d1455,493137997370059949195840057578947637038854067095496213480497863010462053529442347886321125464434414526631769969422755668445374492352778745344440234844921650222251042468908933592427096392427547437728481167519839552774065879675546582631059018025570345089662702355608199159425308063728817442643686568783411047510569606443949332908580445896822105202979459927962786880977320866629906224677084867427073124783828553844781673790064022567181534737291491630261690374338049506616484208925003458665420806444757320558688399607589738186622889724009681053843766876045463922952237987153556857079130211937436332807417780824243772776760746583255450692581719240303264071730459619787995109585053634395820152637603414946889982264238723740298758006840240300707434336806285669945877065834532131674956177844907923629015480526758813460670505775284940136152731572204858532216579072403645934536544564636519627029937101980728308682321396122998777887932461729378826251458470884256959452993986305102904546557889574333382710062523130201113988422889362316910842183808572484401153612725261157979125312051349550216712987583290220945602795666320407061740289972997584549333661758947816964861373991175924624407655884450197548026008717504741832676110260854420288954286342145448921123511040902140301027295416776188794886546224450276293048815118335639841372313351418731486249635614470716515139639409457697554509529292604686151941417500948415167751702738733844429904891865813288844270140183428516419586285574370298195765192412264190227323085255852834740514365511860079007315095429279334987371778270542836097299822088383297647288828442209490829247506708409800491964941160545851125440711103399839284443521373953424075780407211085380915065015334379877711264607400367445853289086056615522525300247953743741788198308762345227529413207156792223295619584452537154980345432249499529940848333776262723993479148627957872914024051067121470535333556929078209672135246226476213870662426540750290865421288335429517864320825605452646675009047635492682231874171754659855719833011076506331623746799641995306130898621322472645856308047919324514558973012169272359518279843275930066747396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1455 : Link [11681] d1456 d1455 :=
  link_of_trace tr1455 (by decide +kernel)
private def tr1456 : List (ℕ × ℕ × ℕ) := [(473,d1456,105431998951741950235266514374600062321193964361669230269292441175927634766902737271732349466774779197054261143770456918240832951378883538398296990029993031051336676775868431115458427497633870507168827185892134439969122234230176225536622841777104174265753476685872543183175661996664824008276683778965317432504138161262078832243179893963587075593535279927808064968748231673747226363522664821895465876885586705162087532977702012179265274799670259798342204932365931766246529330749203888142644312208739305257680474181537549787557002009889678727205124740588575493843172653520689753548202333602116298262644398720438708562129301963274114486709905507310459335373377309828738611470645044578192024575930590919371503825320152850807146536807236900705881858947367518202722879065744905339158384114676125293625565204232340994481561779884032770720639110595445640519832554496322248682585706612895202138864328829284517881831677301184609388609362453389877606820981358187918777294011289375326138808839300221114378940785701874789123202507258225345513005557404184872397326683898915214489184187266710735862528636895560449259367418583311782568392466182652680097711448806949043323413374627917825623936668269398765707990140623140115782591932061126715770197555017323082945474631956438252246053121538110404039314080898491258390163963985223936202267593743021903823519726981861477035042777290082247988658019411027830509210210544855684333716176702687678046539668278173583587470792520469114664472655014989982046327539979493160502206150146144701803249039154841944925546530555139797423294874534901770042805414967277143909017601887059881392080155933431941628322937953470355567200743943592144027431184830892837939344874070534099152581877622456967633068856165004192934727177293220356190609973518237645206023334110349931524185065956489347896850724425158808312592642671709513021882745294431607597498955647409768542003000201523909552080887180643241770687209312544226037674714596357766876663864015757994628746595568461466889699222285181362787723682922850502490783021565907334423747562770893985739163946190795765505986054890515298897288532010167880588347659662005403460027133415643206684822270849461140183936302595926609373278944722887453913072971794161297494799565515639649330769438623700328151693919888876541242179592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1456 : Link [11689] d1457 d1456 :=
  link_of_trace tr1456 (by decide +kernel)
private def tr1457 : List (ℕ × ℕ × ℕ) := [(496,d1457,67556971391486869709556120076352441657709459391288245202686952932330241459575831259852963389362284937352657317915206798312820418941293206747020435593704331307987877110473822253205242859458893461548838639392668670748480443017296935962455956650551480507893342866940380625571476230759923252184363446714704539217596548712528899896247324026645350764621241119913080855797878164677008416148861764442055817133396547307062441050338622976716964081875067603166963610674611401436253384382535999515704387822522138844285208295172816989373716681117742190897718997955794098455421818121079680809366451522362636833682658598328226388111364501960392595701307845586572706561054847938147197809176847707890895618059625320328298337026465751007735837745599389336495398133938355326656527463240535775533515929938888113134372598440286195900034851313288646909735483240479627701044228690061619298431198328717228414194997279882269710422090572968648132846657101415190391348532357629712038253699674743664796592788630464670896788931690275009752319391385400068510614108714827808881271430965834471015244512460869679385892116436069642793464634144841514790089074295040813140503888209556351067410298923175843411519229263419011691136249450885795168651125453552095338046346523179874489464215220116630767663696968262082789085068472421189530849591906993997888381006762583558282055513241969935924281091520232602460228713117774347071050074224755116490751001837841039969540546218310971131316752913815317339920822087468879088042634241097605800760670557997807023516794350525917148279037364929954896915220170591862061692848321687743213584232662183656132517608618457546405202821493721152369879030724975390048086519824356002552783398966095678153730444966330349835771767652749633073987333478337473463489946832557464556509483124295738688789644984018242109510277361449176112599855706372259233197499557850786438968335425394883023154404064609873048585568403121116356891979686870235417717487102742435165068594688875580766248779004635347318753970479811534240474534014979665850612654019996565598901591940027026400240664753933551898812766364060755066901761288561572650884799370795467419405629882182152312548194613807650078310883037863687720738532239659797679465459188651520558236933325917004757247043147202420275396090071940725469512807136412431025603018755508412166924590232832803980835405158785512122122880993030762263021781019959172666625359872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1457 : Link [11699] d1458 d1457 :=
  link_of_trace tr1457 (by decide +kernel)
private def tr1458 : List (ℕ × ℕ × ℕ) := [(516,d1458,151669362174298540733129472909697812319241891901243078104535448470479239485806443981835479865487721679848367701153342393990069407740285799029544486195219445526456073907284320769274468942463688354216002586375670087529638515870981854617166406497734099810577598368136039418926693031815249852581609839352152399182385187132686494434507962108450004657303312107295402477043290021977784383536447744421073246446649831845737612789934234012195575291713856978812955205396277227258049377209815153008776941714508007393936152557368977808900244685135967581611111169558672708141319712389401236699555119193077554309617848735875207115224320297330179423092169707131584901073458231638190561840356259542258603072775319993048290387868753572158567483910771069747378783477059700248315436436628993128387371569854080152679658780481191660281118459370018381493628981084392767529364299853202812285885278735907989315968976322742997890686539900370418071972147265835222818662629066896051782810146733971167221054379653188032822884967576221001952632229555449507990826769697027686086602530566423398671104283597407025755563302415081440536994284887846675601720757585260655681793381612453370887011026003666281670006973725529104901994836496683111659395517242170044930286146688194648858470572654030354992197631877087828347217083428108689216962169765527717024220054322228917664155686019496027814654531639155507815123301095935795747059939182151126777696423742659863730276650144688268338185438923905862158043132874286514027614979264824372573859565436359893740256298473265676777855004257025875471372371782687007742310816040437707675013115902176513348447194838157260681561649796207201157813229164431171748098812521602142165541802242306202545955437554712557602108395509000582906292818272090660160358374480561397122365893479292650023582751851997450632179868436110762290987434906232813405387196215746060884634240742680053849929865260698138707759522265848162462738200350850199413329474961411706955720353448939862476922422824616511706891543179565008504852090440332643108990801628843492763914557828888357443453736927802015373634922085847950183568955150843256651285890054096129085295803857559287547928066140505192264202547059376585839030761223813047698064215714687922933936584305229395911904376976838361714304132817028983853683330864607169985244282306026871362822245202205460483569199154696625240714384904341598027662397377769237260179576436404405552435142307903117859140726048233497078047381825435992679697687023399767963418288380510208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1458 : Link [11701] d1459 d1458 :=
  link_of_trace tr1458 (by decide +kernel)
private def tr1459 : List (ℕ × ℕ × ℕ) := [(546,d1459,484975052915076863031625949641439003259490426618859613390783995431307634375748591531547700656815130402386831744822874743721841798755216028151934027052264414327128784854549640218199022248154390723602191294642755445955484274288781922538554101671733093465670342984446039835298218982078084669181868021041813007950181233483296283752344992115118219496445627408833495078561692611579186301599022218473240454547949743868716959542112785741943612400755480388700783361934121785514939713843733619071852825229395312063895908812912560483183900111342125525971565828805048602219321164742689408345336650414518230388420111073629122589158550304090746565238484165622174924834942700151122612000038322887749941908001111915194018086606431222614409113549322250440287707781956118516463927055286654181651566130029151361586987560480262998934543578111929884969576238722409295551399636826402908664216344835369051118547179377983296147540971215090489757614757043277189527456051239892444614273308151525571096662649725005807267964747193218073838843988297841082627724799255695158411311600416610283839380562170005253055038364940127262232606095567886070201196380045889047146353670209719577006718252538551079422420994859769648422479841349187549897671097317501986195528401787274449961054464450710395986631929445423274738861809129028597265554637666892925804476396295849202915856833052374840776630471121184187127166609533294759249648138016944852214990934835844190776120162051584420607873874061405476802078744426614137397164350755439951648156955454376248828620318842115809697684086915619611629186003650951123894012060518139162386906146759490199413452087160816898611633216688160629382378086795249321069210266613292195424468676266724240334588888151559189733275991192259980912071091741780731803443010227874804128265533678919064962771875771917879159512803063908177429931593631380939556303382882509366888226084617522573837837307394855031992776676757861324552804968852390673152428942320193523692084992135567597042768041093982607661763945806649894580961219679105782282482700971857605567824060325333386278952437364008943537202238942840904335171474624095576733395018976340488412268491796998859932763051335432025640675068319348134505147494494109000902871335681873611623271976143089587566531813616833699470656853528669008573819508169213502340794658377007839121266425689510041162669434086581733768767542968330774703894505920746450937433910540075149616008929715969579275701607319310157902127235424777042303194729810541979376887271501411487840242196396377346034511361352228908127690752828733773228217386048357431093459515077171300048253073156677339212580360308658022127900503037902848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1459 : Link [11717] d1460 d1459 :=
  link_of_trace tr1459 (by decide +kernel)
private def tr1460 : List (ℕ × ℕ × ℕ) := [(566,d1460,1115742353979373137053554027575687746862259793246953796610567657729637931568244559993002571154850508607982939916651740827928033792451672789995023818765489474473921775074150085881731785145239484028186645759898639334136611729206460950178115083856085584109660847211397658295658783926871532750494010511188253475387002427821618901583166547230794940314232641708889787320350485561106094999056537358241047647024808544809283353279063203226996856678640686138937490629956726552005512582372958935298227904494493265828833371358284431121741553088685660628317725050333774961502226562905111412276081224889208886452961866461275971715142098600004037723242712886342615365040801475202796755539874096204288067728374398257625071621986240308689090263894460360218659223625780302902686951180827740545088848736171645788953576215237002913075220356056133403069414014620245070210137764301098011305820885658104061705949327022689372969025124369409860216388478763044616451637181717441263408288564491839651202835201108516418311169940511326395782734908077079287309401974627671292627078090457866785591468009184668008322732266990142151557897131752699360275683801371202412002803622721643684506193028112963937280545147490028211846242154770594259790263406705429602037992059943330668098232703474230711204213895811453747388157873283522804156736261010496175765298994025338297200472223086549980913829653214248688675130638563985106473908454619316002306684765228171065540484556099567992673899676085824309657753682463103426672943821770842312367927730885827164828679904756574458059386982382949525000411614581236283193704007589966281624291547127089943766537171107155944943602232360770897519805592264079818859640468189128450162773787651728739906753640454770210965725354369568692870837726010404069696959100153983661066708041989593448807351377721757534928366108715551043579178906699796300030195307746448960250901775293286438144915636716002955654791932761653939650404624953042552910023807237552606550627615968582125182075046668553479597191126861086506584721715176010461315948859335162461593336450266873818552059725727034620474774594121565450683962334955838371452131901382571990631933617761847153708503391869487914127017533342288084746532470094070603219824186803697867412930681004587519124720517501087914160287298587530769099707037102666327534034546621143381434192819997296416175302542537568563331804398156329167140159649053020146403568178488885493032433090667060803434972513498539674160494290037070037090221294076798298397982998106922447043842217654109123194587359225301628227244346313899226760873267388277180788445709366981389914632423449058290282606113451509021595573019003440264676052909355287624027950458866338110514188256224349982708817482498791462123948253627719883096064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1460 : Link [11719] d1461 d1460 :=
  link_of_trace tr1460 (by decide +kernel)
private def tr1461 : List (ℕ × ℕ × ℕ) := [(588,d1461,10611440397519107061165030040590087969788417325163616376558753818377042523240225491133977764026878416753459629504972251241695561810554363309899462104494924644657563261803092835806121768861738073513329760808348119014574755457223384871590554964432326908333572481463957145873438185107313808722361323583019513396387035169938137911494000770269955260789911934554125603284487583480296181015083482100857796185030405785429221688978377913736068991293173224598471618290693758334295427788989566402701807258799931306808597119528916778768757417958482449518792919691650128295513212114332692371198228761149897562995499128415364996160384595175283515391049142832476270061755126267014649257845585773036841023232143606838054549527904798302664562964625739747553970977783371694746731257849506800396627062334752804455877534175610809477982401540426499596039141942946556889289384236075147079519108449364870870026791769199351078677127369129117470709908324832654160741896848948981141581251522786188141465367591310949323708992407287038034681434344895102850521259967171324445843666454997706873725701812048756083370631152355404635926702888522414482694706231699988778278896627251308080185515403563684710090469496267171264771614389446425378373939057640959760403844205259375922361113675063817462693599477190364185391041857900383936666561950507670191121182727364517000457328443705000279282235067201053485467766311092109256679382355149976463898522669199979465004888638684187659045146192915294387663546328805243463576741794336684891968300410918632525100760993588861496087621042408886024759696739035214004721438214334052370004702407842075906791868718821614930817402218521755768956735356765761757585131527319667408285531841328746436069154497883021707472144351130876877160025097461186913582296291006496164866270132516374338845516181558409300519620365698345294228155638578512116933449527354693098719361589760050881463931681621333516422523848816300554047005854953456103105159150446632595794905945645495141584952248478364484407855189506255274624057061844832466600034611696243661119558532460271073730574044577379476205653946188661689312813849531368830990572218670319686197595642679615703925738121718622250253459275645327644510705887212511899468465416062838720123453640425293187844762084379540066191470336263993925111200746304003298021517480313085086495146062852600147443974981672369934295835875695975813102762132107974601034346952390477320684832010106628988044432399855936351941989117627140315336557656360140766999066769514496406131398870635910131483882779481378157416461739759880636260689047603919350203032579320329550328178685322499992649527307478745262180176650967153731911229371971968291503447086129041633325976941655385882708921427714763573052852145744992836332971129759348117210280087588327239923259248211510604161112070424453044390467678140621919289085531193852297224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1461 : Link [11731] d1462 d1461 :=
  link_of_trace tr1461 (by decide +kernel)
private def tr1462 : List (ℕ × ℕ × ℕ) := [(613,d1462,27886380672029590774129892101970501328250459721408761498120675602306476227402796118414017362512272183597167448213097526532512992723031502626716590019524759574825149662684989571099496025253749258416886064781189841088059701589510900193870091778354981802762282388394156315022409019127685942923370883947877758799326428903190935911158038683141407349910627153851530386061016670826731062855749986357851359679330442495313708162548395620621591896094593221394009603004000896787403050301480945514612932163696064230066188517859452220983666492976337735989784332210599095305464678682915295841953782597212182526800067021635220659281428234039329829745564791213080755001379608061474122187925426367671729031357530130165184177359674756740340854286547726208426801714057097656685503493366905671120492574462465623230702074225990169602523684718166808444325456285943155241091687553601466559260686523131660126649385841891187216692978797413225206362084201935019588517169361902267648301161344524173208454095559052409422649284067299199682366792073178155087826979705283295236209775961081347847653620848461225527805688756963706660596290580745926393505030842190354330688441616959603427389655789863758608058511640773466262783124219701334610033069175824247409200929934512277680077625759107998825368202488197644327239934895103924229429657233358795746076935068235248412789600616686096327283425394926842284116005210951424263899817989515880063478230355833175212822731394649801989733996376767350369817523318969381681505267621752143238944667223131026442563245394671242615214556526340491164657714197442157222691955876724956826739921927127972071928145551248752782448638664285881078335754494541601684151789908955184454260224546336832883267151462996758755910733287929707707997809592279452046832017822761844641842342664143403192160094580509030938785717871609410126018826067998133464779060433773208538452025814074869404193677349949282339820755058459501624577678728455412680669385279595699595882480128285597439311803037969453854674141957579111347987867949400248186066746360602387768636440810426734584659383900513902482245708438999664869981603465093089168647071444341473948205509016359356926449879435261996665318469944544779350774587360084910759297314757751024703649615915491061167359890843349562884153048397083311881136940240988208931452688428117543143356275643432719522089540555739096324533804981930122502785193933892154912843975646278326163377439127196415070770448482551977632673645468463804070059371189112486890620134620131501028798079757062296214443108940706334608547647773164250187133674157657155615914003119044848031310241196530028649790992403130052805112554119066287660781417247201665656060240423748579040834518761907211757715609836932423780632678386921680699790880325429984157383214773571595157713783408254254335163910662866640531527398413031765848315399475210113906783655726142290935692786636366752717867692517064081857045120197720571578160439380144663928024458325633230226826047676547080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1462 : Link [11743] d1463 d1462 :=
  link_of_trace tr1462 (by decide +kernel)
private def tr1463 : List (ℕ × ℕ × ℕ) := [(667,d1463,3573282796375982178655310165425745172473148813846064940867483619838651552309938202977236318537061821471626343628900157759487416478496874779558424178077311133873285495526953524483522150417587739644930913555653341213802137156553866785387494311399053521796033598959159470410982469191739523267196501314769771611997970378819594075670847999417603285527972455209425796894385776630511791883386420765717063971490595415770353070568990990514801773373946670135327815708971161183041687276793953463978527235403472810812998062890009944743224617499734321205661522940864527320242621529652936250063819677905095758475214980812732284168478475081557462422351160915518154828054329041204351117474878748433089389667129445175247251874676928476106872429253883543598362322097526573369776853278684439479071484471894455206701634428837772661724323883287654979518387660272461475245209431090178711172179333043355720697328091472793601049143612176453199536554617642313204434675556404184111698718488649373243771008585463236414433623582445762317405503027523503696455910262855746339096942425472477434736475030025750758376651829150596822020071618149148862320799177254610244145772462792365856272240570285687063946537635828788855480904555147109802564018659948981520865094045291328597118548183471682352315516789470559817990853242879375222363776726089850426725932268166474759298128471896572194928862086749212754095575806345320124733624907496658625984676173747404782792547371264892463165340338722231876825004276857745970471348756891222978320353479346258868776372628694740476651799263305845177890684634535206114280101640522100490798763981602012313161303218671677388415279684392532521821181428402837292894582503872433344596087217222018308538870219679825456853075069639094745832259000536609245243042377092894431134693691085844117982176370836079331635823973481403874922167113095077939677554345256358301971545191844787363084209345134858718671412461845105749090921256210196464852197639718926961618463198146753363795595546729534643554030476661554072507676806519438068712891337478541869036213495152281683351012016060142358761516189248800586935716993326406821450081782927343695870593493643834227817888152697190171793130186467495146205063992938904301336072936897618725586345920049333301266130681257688245737720662519579008941942001363700662480200961960490571336251160477894867706882391267403255942453800349765943754741391591659917326699422661984914250730520285225846918591943356786240182262850955938404869144896694420677321236511740997177225197578946345454647552596355135931770202736194043588542390695688568589452873379226981088968162159196297689024478645242980796508760930667416695725035686296896661094929832309354178906196675762338611272841340972723178906049404742943447327158796807587819008015950459433472300192776867524188237576300833471783437222301850891417190227193307277783538293458735263402284998456069142881392806918682686024421748863685106659293734651220784806387874411213737402936860462741108560498430857352095562427107570268285168574120143969594663857171870182926352974299480289519881183341993850157265884084525915155664736855979372846609382991962518831170754711766764151444307035214533245459046319966387784128626329799226063027083783587314938965655567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1463 : Link [11777] d1464 d1463 :=
  link_of_trace tr1463 (by decide +kernel)
private def tr1464 : List (ℕ × ℕ × ℕ) := [(703,d1464,982634807489300578368240321730302848004992494043913415998466189270889798908355793658781056822012174422675611050253397222362348761304544469399373450986272946131123141427786270909758072400241350685478263631818616994506680959617162002422097516090971925630877453158657579195941379154698716957533469661764473393954896526986344099058147761231590806463187536497664475655117419891991143709627576960663887738065269322969633707872334439406428818483541392828709965424130017482789644055431494050051259733876504947790744550730936007385954827554171905820516495030074878233950727841583405679751168471672615518864358507318533871177735214197580580741583379981955785569233780849989979026597140193802041291318355317540101945817484521798867932398774716762476536898342172721265784654323096929700862017321399676564153812718813383684404003602975155247355574928504218791792759653645304073333163471987529391831906013472144038654589762525246280164639246181218233216106114245578696178963579678613234522615814267369691785624598481914827648180204026837994958298746874202266549217705687598575896762748450417731500301859429796972023750294042821090454461656949914159059350451086087946136884702507507735816508807616999787461472759454343705509663967169263361510878500466845048020431874761705136483600983357971308431027469084038341128161919287910219475662136092084952938627889367949251591322245047896000239041860249921839627410608572042045375094316563481569515238163532992351527214773123624088749325596033592847872471156280967397373931771950406536632073881843245160257949827822752308648585973794091111033520927793345297219654127278335285874344797717123767268265668648850505875083353267315781542650410444792163620159957490766948693349841736999163705854752478838798702643235225938282723107079765456299680325888022325509987625567687116158177163563245151510459268653217993587381366307787034218619928733714190842861584852883163375985580102865295407508840388693185592619652230857601328698934858871432639039663646377355582697531453798181779244597554800576193882306276540460882007236525696320695464372690596639738287697600544854456511777014013440516018776767946036297978493468245503260504620159193798353489351312200215811813136785468781087148345439361640337827910552967063385860358218510933125571630777509596433413350153470685441399950113665596312009676233640283207547288974969285739801925775734757737590907723774739844201185007412183661395616009566264933145592492982097382011611142949717664379911469078506090930012962084070652252824720567737654927085158825473406007508437099272621069663275200011397312903999127746153787558727875530436953683699340852742303046155235449215894517736818979863151437260935909664686959111910353367648359995846029313178943243712841184883644803456209148421413567033177063586283704594768775206250382540226957491525502790020317390445582780395641606540712438536837173759824613466222554965033472136273870924206954330930001224821702645526667940309248010913279757705718359718280948946664315591340660266147885309566130242448998636932926848820863023833658913923586686642711043608129052158135465314965452084752236947954990710426244806420157645739365648492300753101559290079143122862258949528405523721643499321323475822659624966450065694746327887923170989323301414716552291039088056452115588048242937065260562794280653989637317942684651415728342662726112492877473050324173591132883943663711584588405097265561610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1464 : Link [11779] d1465 d1464 :=
  link_of_trace tr1464 (by decide +kernel)
private def tr1465 : List (ℕ × ℕ × ℕ) := [(762,d1465,154017806586606760070490206214250786704049752359917504773660391999343975541308864305199327311895295396217050750990653602478558196565110752179880391277181248500327308406156758649499874572950401759228294603578500383003540720086809011004737405676019585751610677391445426256448395043710982017646314116994755034328204912117563746226874687891735882848054631121994671196944284264088768524313534211321799488251001785868521906302391459157171081930090559348998611080964794637287433737934820681245256645870020337872967483676866791650029702538765449870882013890804051887128409269918656959373620140474367536813575941571308843270047750023259384528611842763741867489817812377098143664305141051748074422577301224051481749768506841953840118597510557092253225570242395508832672947949953768313109468564414687075230781665475180243121279067039026276308122851667726013957574478096778426448174004549371510849143218080383918572606485850137405827347175115161153974175025376034235723417103346915455333489389138722750946529516731333290788142130119473615471693570958311554081735924154938679865561967852094422019283865805420118779811411212994562288791903184755942032994744332280668974302074708255406780061477111040847068525138325118941892517443402686813683264722250003055264621980293369649567854095860230658697674029934228787053579103711712427716631164131625311181056850759290506583220682152471360912348114980248669225555153792037280820262199583290273501453379579162555437335133884193156367504889384025323309762023669454353154231125092639861401490695354821722877166242301279021240130813576820109319220838314537590443117364460965530958973450795532758424314199636258116819572461370382723235191173045826845329889035049091037789135089659668308523630234325679309495473394197521633385440132507594217137043131724233349969493157034948573737147568314672342252159876967359003424712358819943921580658524722385356757794808041888170171393717760039377159648982267962762977266099992641079437285156625978919500554125927175347496152759359514522234104088913863379485237539468449508427130291885487079708408891356600553487342477616087421791721933520456708761734112585901078124406303059745478964967361402506678324342141957332620166320958640960573043257549165704282588016274860879147780133812373838789050827762844899516827667663682007056876383033217974275876420125154314277831016191907068142822255236178354706939532000685800915919848544395061414142642572605783224293448403576020129035885166289018803058454581197389008018540008573765975692137447678275108997946881125012924821798568726472549815171090127759606117736725687628520598670091962513761209904591516120811683536843325667097539046343601236111151212727375920690524241865129443989238947690558563459043636313600944710798602637189927063162653681590345293401786218441507487988319888945946221949261114710511816195931348982155297692719662329455831401978734774582076938082981178908908141263845124241157636685947863501203609739933628906239199094310212588734015024327388198335159544016069636755840772347442705173359081273023232939481158689774657124422732470433507371801780113713210182234331835059052427268545565639902480186604940883963141703237694037259552285276857415526882795583858300021155005976282549532207631539365836908511232460629616936680346232529631774177395575450794095263740127865303589456965217769465851369291221330336169744406350952330730390495058386521452122732625323878857465331383316660049683359656115906483327898886660130472630535967837928922439796988746734082105306566316171541416458544996373230397769713764797134091049480155844213611498937377735278932593416882128901139509161433010633235878140473795830602921157538641922726391920301517113150957043980697601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1465 : Link [11783] d1466 d1465 :=
  link_of_trace tr1465 (by decide +kernel)
private def tr1466 : List (ℕ × ℕ × ℕ) := [(799,d1466,2699187524266481444795198364952463364932934677103311911114489854718211815750696908005582816267361417273671040554903358749043944300059367693628732716008283267401776661796829922337936661161763681662197800145948739029636513304779254244369840588391571120872528452184948110980787694733747754937031745089520220419255262708722364098623781010633519909530232090299316741540939668901249871582856441459633630261924968220317390425349189486124264871960321747976312499386913378844707421995375750017918409904865266982491168970601945012220152342445962340040964268185294487343444539508194294119040114105633018110568985586246667523610098640474172300004013681237025500079991340183170276637966637924879286268495496342455091157080111891471804372727404356291998376539597732704594353762825410897052370412966861716773568383852754743365037154366717892100698909381268276623243748962741028703045015756527304358730918605649618204521680807388835612715105261966445086345328023424887635478701438482286729304700767911044183133707922332454853098764732619663587128003610376263007960842661803150170141080694629957687405750949718116810476343933853246342017506376383926792009429487247515071361021814582725902265976076450509175139753077102130748777460872939468317706880427521506140135493658802273887212922040434606268865819939606780749576156827424549366210584279478369018312424446762391078825657948572636608553649345860849402215483560156562409538028636040057437869405191521259774653555422339556000726965521557415996897068849648332085885157245559912981144109014610951014315949945205950589345763631132863827887065995103034429662114632660656289488513224770420286580528766070077964574969627396506578403293494188723278685424274287514954287646314037057918457224351171849229528245859128640573203189468789800946406504278458963558143990243345125023081979535188176290826702084609752842991665792164783089733963056845530787055380185212905680584649504107908196029329369763114778264131532896605607693798771110894961580983330987070016523954699704190752875548964186079071044112147704654157639585656795873630930947674655144966646229638663036952541467477650320526836929518541570499431209445318530592267863004223744233915121164868090143146489812464898810244457784878822050380038261125428917022321023785713375437825756176368609998699686266123604681270317644297456322378410734213105491570292332884239414552673422937456868379490622840225928564276681526816047101124398652364387010953341087398798313328201545839527869659551550861965949581911305691463577498276328703025451609810732095428816917010529230007790032644171269762859334726180930993566638072900328984384067233659939271627125807455530461118226032105120523012079975248276570875392889623428798746224997477048213139073153137952095221206626796155799847505792704925805605332679105741273115730541764134313246929062007907476697223489179804546381210009925461660183914815138551310746777420295880281647923377947743837229402420184406055781267318381081658454756995023982152209406394940422002406107584765422424874031158980458388906602036867160493078193751581210136538418423235726754073325206522427234184035837702156471189616302787524922423182693521326712187943508824897129755526018384383303359323646138754358313622525508997448811617104364866902194299854238081713985021064841917208158155936472098164835247862681181873585869826503481204526481768904084972866635341418664677939248698467333044191557149409705990623077634776122998711197258166997809845511659565099956094527468146601276064108219384538545981437056140655968552570097757541139393903530841532747465674036431716863889942248276959970735755706492308838340016421982180316296016493599568624069558759296649193134959885172094843445199886994870676057656719848410365115233164718336412916243957251052927470839678460387330707615842314611464585665097710597360358440951215730920216872974509378668969851526562706049638924300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1466 : Link [11789] d1467 d1466 :=
  link_of_trace tr1466 (by decide +kernel)
private def tr1467 : List (ℕ × ℕ × ℕ) := [(872,d1467,11377034712010618483450118497886502592083034041169379013352928459144898181358608021747763613463357063567012267794946519533421271252513862346383034507688712251869111871344630557897316117622297049688133899566935193566890031886983094287494229789436867411800445083929986539599824489125371379316152383864894649144557234490332833138630000324097129617905136734598163364657648319694685933761868570978254478696077571928501252330588308784217813290933564670401927325527834328148127316705662005214982100512961462408507884755910966348761485410074614198716335128416485391619997602030818124604484369686784104738793209269692486196218116093054069095733095007956651781725681293501690332850419123342601225234188351462501928964254997294265840344191371140622798094949235831222080271121416095113984434333248398270409490886780409038211305654310409789886199131205044714080800408396546097718447284827181042723183133965636976996352662318383633841306851808157623353631208731159750317021786163800572334955952002178485814633237477211818480587967849350723673323024527664577926982338019663881714841928857955780788823696811856735898759455384977107941274592917090987815747628679657092857101634346228190178861930927079327931943949854115734624231061012500413578340739955463868947763071943590896283514381295096738841882177122040397454621386425912298881054922850657521994962112905434864681752229165896223966663685705588217927820489909100218527275134563804202593609068886012266486201836522659688807572212858658294400641096928439491752996170002157956789812691207082935964685126148250734407757377129896620917813635326738143716666368478970210099854390254074977213421327777949740768832392804828406531764407343686241181952436726484803151831767515455879788326716761671973001905712976131758340563493226147581475171373534330680331070899312871453636401808765787580646438409898160065136692533435879026091238961473706427798701062724426202834312258084000966232100073212207955318654026785423592130863711592005408571419440386455123223522951678086810905162816935564573747551826775276782731568923315751324393454508068420551560651827862651422740016895198422275016577004604439490547414897635439892149888961264238910487530534866938921646182293549193519030330002149847277093907996629147184558725131357585151659477937024119256545771572397710224291578126128815138431693432539985192611453718766153553178334567754014013197772345796486833606872714961983227231182683588552856428056718829480998171079096768326876898378487853587886473093400281888329075623459897364815377221395379398384648491549155700778842500439515802405766084022487988617923900854386607318609646904479832992233104741888982044382548843084562113417413206173797489191222890666957824676593807754784105148844492640785971362087988204875424963550540545743492459347285227842839536165208949440813917275992163758881647589812186921881141724492071320811748807167978214743006985072785660706134806709962862739105922786846686974720993721993566665095509792968085054081310955026499741192473969761828151367729176849506168840878407999741146718862349093051330838055433189206048881892197275665312099445208474759527427004557517139369805139885286692021293909724281189413412836566339918919397100360272902873990408758459576333991980801336354841302471616646691839054708415637249901158745560694950800627243093011003989899766447551793025955191769889019537652987596311698612621472079973708360322091818491299037468446316414007556892940392936232812180427478963479934473089274705533924290587121730131057863486323150039048863590621753712538772648553597106225353136592150661782280191501042956952184516824259177451367905209310810781465145516908432734695488303705939892685394283248447334976405599239768836494388339938828448093474856464776473232065714789925199211862432398919520813725146654981782301404559010661577336685800842406345056237783473728860364131644023051510968562150363016281730046499435285244704166252913293065301054818067217676968183059991803306203637912086128296877783865431858502772968971183992580654958211217029111920759763652676246951981254807237352314704953136161443627090683081632135990021153686639439967649312563783887087313374073085964289182978506017576886407324161078419750242717268859670146150416711935316066305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1467 : Link [11801] d1468 d1467 :=
  link_of_trace tr1467 (by decide +kernel)
private def tr1468 : List (ℕ × ℕ × ℕ) := [(947,d1468,213815446207211871600766902630598301837785567215764614226095535547283817274937427546941257785300189395018176573056278221260812008800060058697948164512358512785272770309904435629619932150258091605547242760205624998466218188748925301349708488232592296159643770805651852601102937796866364898528022210687444872486080595316330039740336937905357879985496749998088837410074918320376318459577660448523905286796002267059882032625330544956069920580943080361905798716334598716195924502626237951610608461941559169859478810513586533387967968086878993855847519294080433507701747519299884819112144122948946964766218464446448508788886214650884017237335276594657958546119610107142825408235970454679673043827098305464349252528884489145222172185451755583259017146820500979904919906221434456057475953731309952335150445037540108879955439989611769697994672270998626316738084752715115311839988296563792915288536972963547655427113215705612465854115535962145183884638686954482901911286338587207629855878833962693317223154193588949538695100776555788276655268539544121134258072727324695885781929898495435324298015170427047084280546181984877538963533217248847540887873382482062224065269297925142287024388374026502768092355946930609296645148253617705850716802737605774522351939593212022241408686600600421122415531424804155081893626139625391304624790977909578358865566581738759071703169511282601912627648426397630769660171605570513316695890953907357089958356706625802497678234930461182624192168037323663024130249235120418633662670218755479848413337740759636737977657665931050209246158970042832350836681096671721067517626646489573539756317763614450785246368336434602019536649341310174368782699459841515390859533431452419763976082910397474388865142519379592682547336823546998860633714287167879873003853222505026059417949024076003876345479945425486970321217575073549331216477638118120521574404172497143578354840920197138538987410383684893834230730303764717531346068316566923708817622544733727710730740665113196959201763934002700493410984821705480190146409692634005089919440686515767244891361179733578410919227432162707972990624041989518123696110808340761558556139394024633209910813629124687719094984427045851497521125007110049483764026029421254608369517811935259477774503861066781801878932028406841118523428312336111395690453806403788701100585923512269282403928802237550754628142903822989358684346280720317121793857893806000667343746120240304844365625626518185259906089449644066457445928971097204988856078727301326243623697762987950631559565152765712769972828747271189012844550215172526210629823604762630965888613361168866177615852887310800146148715025382906279528528812863297252258343323385878728612392031168492037158849822806544067554767009336944027052031855708396513097323832160453279845297764878417843125605378490306849597009891235781503625090843551483023087784790156180195811140839846103589862483761155315446018344654600315737496847956256763746364738566901867762271446801931950992618399850225812429804630846352353865248809350221459416775578854224771484381895281913655209435033999331495926027259964819805424507324596671521087972890339855987830434489078920587795687747345959762594566176914135290053473466600517327285999106604380189692500065051022852594473690201205291543651646008109624090879305295278430222594744176577834023713337558944354641392379180865205996334589019573130262857788129639344058744103350276642172210150824870718214627155494899708277316396075618700524196259365148657818701735863780018379547261276901816253805553495370713805280395020501519022522531725381615885376848196332128058190839892806725363743287452002534148265518588771551139677651099607813943369225317210181043335903104138019880993691148879840484164275973065077386348946115344262594576929490827392581311560150408089296070716612621662132195604524098278178858692328476427488917848970753681903075435912123995441728366557085511062891363864497949433234221383060106731628379461718646843247299829408697392828050668192850292746035444085634931914946973244095488069893142629159411973834640944778137329028050689219991640029006177757604610436841177032472467479997264140060045648958273530961678765676350998985852511920024510592019453220607629878786021294213859188697482456930275988160080545654467541458544417813905007923813132385579160457989786398725216367909782916707425815490312210883874278658540755132537812532613314947745287567370581691422054516634307721091882985039242964693923263992385879738213983211376182266512906920660897401971261939055110666418282869749809591331682443122152001735849288575468515433881226610130874400770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem step1468 : Link [11807] d1469 d1468 :=
  link_of_trace tr1468 (by decide +kernel)
private def tr1469 : List (ℕ × ℕ × ℕ) := [(1009,d1469,9720034915012542340633294954765650906144177026307630887981687270166316833587347456649246320402828121789232185724327808953554776270051018343559973768339592554747156141770146089914363616599095412094423787160335205237597853503158944756407410478041814623350566158245051700383602178862239239976168936631416290420512709643222162481351114953531152520670936382647966788672407892044367816185047466388895227368955244970793685842194363078781857781288886670268730008322925921915254013450178079966280338559189691636500212751904712842087297550611655938234573323314954848471034715882089844998669998690102088458548866264624704939252717754146518709167091424359682803678970533577866033051695769365721897643427452031062480138183166610198626544241466301452105900046574056548431152417970045638704692198856101979366219794773729797064140154028706073001486331135293971472641811013986702017194982086915108787143666771767316619235693266697768167290002041454612599201652378843981529524647437841417485230221346541820845602925451102139140722902834247118228418482494650825388976427195515555077337550115540325211071103829219653140790929221916056536856567109989027231009994407268521949426126039353694616575266893377872011906872981109710005032730278062356153379525596082733161073545070087341506363240349977571749110553345316523036275661622977740177735190016025343707879972354544394204523136025115891988187880077565167351103693214033497127982250283170794146675224033348021305699382940656442807226451169782391737933664583598904826195672504863043759544155833641420766941410059330228517434038688572582371019181348170942440355537940136366722421828521106895721152896012911679999084719859498494418431929750086065100120471670869218357732039683474198337354833406882750664063755321787409279331439958615252891397164144943110516621891136388985939325260897735212886873330966604472630894339420220974232421505565658205011821098183323001182490621513140443983559801909267186973084648679659970899007687106295118252905089622290221513716439634955482386086891026066370008758053976988509124459376308908859858519321040105908570600060200849597951615746140312632049169225681421099455594022298727909104706184606909823313590631630040624170187543707108535248195571509179801881364438783471963493560310177029747623833168886835373893276739112500864531542954315683533751557786830585295937742449408903002531077459340875409547214606250003114504702142587753130009808499994377389434880361001319385575154737286006999854884595349854849151170217433630333295593447745842651933572705619284725111303175814726361327106257316462015414454008624259840346430369516353528470822769444607649765313070975297496838452228468882047007076314528363254025692920356601719653369397973691537776718047065135155132792739636575117064986321098782349183942609510812128836713883551633217265554217533320853866745928626725025647722959228019642469320164548824594947311670802110453194601906435121557640906217777125559573016616332006703109688831651799215734229557063122257840678260667375704062236869718555404195124142658613764463182569157703483909469579979760525906809178530853299567444829349006496485286371651916113630158329889477293938064819943482427667548319676388707923351124368959658459234593086861279705413749959455549548705889690960092308833250304069153185037694911866014644123244153367983341955182600549382249381292428812436909329096215444184672765097223112083939513102695113967314390649956594491563805882555757366261953731779012947259072167547071977963531103179346101138344561786824534980927952360447422050880729980521737542973643881469554074457363466351383012823359268319072103928147296245195585036412402401952322845832717832006002873888430212456431779855955207407460969523360562850006259882495384864580990464509403357294712330508647896208538128422107020573436061890853071637542562687123245816822075183305733174955182525251769700830906316518009585478790364469581312584132497701028680922323906662195867326544205861605945064505597228949864414319267973392786904115452158894610876534635379288206843069472382445349356826255640439703647117970514459766718839719609498541052874782005888508392792441535028362322877091334602595662370004615481503464441686437333791978629537305551109456803853004047461683778717114799365696248966303365603806218508366679146104678880989092645348461887029703618590507097653264110732249371176411040475556326206430677991998788997488045014122404369016514533304025973256139724536895747523237657825377894408741367701589520941344609831272152669300286314892770028334472931241571095460850450830416919737807525555516157045971612095785226630295433021515408152629640505732536658743448277533278961585657937347135727787344957459777421189841278418046061919073306337314250675533976278403011267950049020403025997994750269463520259749740517089735956819142273344891463285266099430487318074750176556298030406377128898904079329014242806101574489718521865)]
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
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H1_R1.H3 := TraceJ3.pair1440_1470
