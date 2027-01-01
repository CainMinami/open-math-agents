import OMAReductions.R_oeis_a380414_R2_H3_R1_H4_R1

-- Prime power and totient verification adapted from the sibling proof oeis-a380414.R2.H2.
namespace FoldJ1
private def getJ (s i : ℕ) : ℕ := (s / 262144^i) % 262144

private def InJ (s x : ℕ) : Prop := ∃ i, getJ s i = x + 1

private def Link (xs : List ℕ) (s d : ℕ) : Prop :=
  ∀ x, InJ s x → InJ d (xs.foldr (fun i y => (i+y).totient) x)

private def pp1182 : List ℕ := [9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227]
private def pp1194 : List ℕ := [9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341]
private def pp1206 : List ℕ := [9343,9349,9371,9377,9391,9397,9403,9409,9413,9419]
private def pp1216 : List ℕ := [9421,9431,9433,9437,9439,9461,9463,9467,9473]
private def pp1225 : List ℕ := [9479,9491,9497,9511,9521,9533,9539,9547]
private def pp1233 : List ℕ := [9551,9587,9601,9613,9619,9623,9629,9631]
private def pp1241 : List ℕ := [9643,9649,9661,9677,9679,9689,9697,9719]
private def pp1249 : List ℕ := [9721,9733,9739,9743,9749,9767,9769]
private def pp1256 : List ℕ := [9781,9787,9791,9803,9811,9817,9829]
private def pp1263 : List ℕ := [9833,9839,9851,9857,9859,9871,9883]
private def pp1270 : List ℕ := [9887,9901,9907,9923,9929,9931]
private def pp1276 : List ℕ := [9941,9949,9967,9973,10007,10009]
private def pp1282 : List ℕ := [10037,10039,10061,10067,10069,10079]
private def pp1288 : List ℕ := [10091,10093,10099,10103,10111]
private def pp1293 : List ℕ := [10133,10139,10141,10151,10159]
private def pp1298 : List ℕ := [10163,10169,10177,10181,10193]
private def pp1303 : List ℕ := [10201,10211,10223,10243,10247]
private def pp1308 : List ℕ := [10253,10259,10267,10271,10273]
private def pp1313 : List ℕ := [10289,10301,10303,10313,10321]
private def pp1318 : List ℕ := [10331,10333,10337,10343,10357]
private def pp1323 : List ℕ := [10369,10391,10399,10427,10429]
private def pp1328 : List ℕ := [10433,10453,10457,10459]
private def pp1332 : List ℕ := [10463,10477,10487,10499]
private def pp1336 : List ℕ := [10501,10513,10529,10531]
private def pp1340 : List ℕ := [10559,10567,10589,10597]
private def pp1344 : List ℕ := [10601,10607,10609,10613]
private def pp1348 : List ℕ := [10627,10631,10639,10651]
private def pp1352 : List ℕ := [10657,10663,10667,10687]
private def pp1356 : List ℕ := [10691,10709,10711,10723]
private def pp1360 : List ℕ := [10729,10733,10739]
private def pp1363 : List ℕ := [10753,10771,10781]
private def pp1366 : List ℕ := [10789,10799,10831]
private def pp1369 : List ℕ := [10837,10847,10853]
private def pp1372 : List ℕ := [10859,10861,10867]
private def pp1375 : List ℕ := [10883,10889,10891]
private def img1182 : ℕ := 201508059010777665087940075289361933593315659942095369243106354500133589403283379484989632845941830725304611795393
private def qsJ73 := pp1182 ++ pp1194
private def qsJ74 := pp1206 ++ pp1216
private def qsJ75 := pp1225 ++ pp1233
private def qsJ76 := pp1241 ++ pp1249
private def qsJ77 := pp1256 ++ pp1263
private def qsJ78 := pp1270 ++ pp1276
private def qsJ79 := pp1282 ++ pp1288
private def qsJ80 := pp1293 ++ pp1298
private def qsJ81 := pp1303 ++ pp1308
private def qsJ82 := pp1313 ++ pp1318
private def qsJ83 := pp1323 ++ pp1328
private def qsJ84 := pp1332 ++ pp1336
private def qsJ85 := pp1340 ++ pp1344
private def qsJ86 := pp1348 ++ pp1352
private def qsJ87 := pp1356 ++ pp1360
private def qsJ88 := pp1363 ++ pp1366
private def qsJ89 := pp1369 ++ pp1372
private def qsJ90 := qsJ73 ++ qsJ74
private def qsJ91 := qsJ75 ++ qsJ76
private def qsJ92 := qsJ77 ++ qsJ78
private def qsJ93 := qsJ79 ++ qsJ80
private def qsJ94 := qsJ81 ++ qsJ82
private def qsJ95 := qsJ83 ++ qsJ84
private def qsJ96 := qsJ85 ++ qsJ86
private def qsJ97 := qsJ87 ++ qsJ88
private def qsJ98 := qsJ89 ++ pp1375
private def qsJ99 := qsJ90 ++ qsJ91
private def qsJ100 := qsJ92 ++ qsJ93
private def qsJ101 := qsJ94 ++ qsJ95
private def qsJ102 := qsJ96 ++ qsJ97
private def qsJ103 := qsJ99 ++ qsJ100
private def qsJ104 := qsJ101 ++ qsJ102
private def qsJ105 := qsJ103 ++ qsJ104
private def qsJ106 := qsJ105 ++ qsJ98
private def img1378 : ℕ := 68815541543996706773274216399951286711829952247649432214047303720612107618056552388115295750318448057556667530392257306187323274085507654851780078511431719936760354350559323621199596106252294621780560330822821671123035086760895157556731557547019877283840861245238282803237940136574996395751784789709260207762001086106184701047160307067280071878620239803556186139879294891638724892311539926644101633972736038443947896082387989185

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

private theorem small_prime_500 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 500)
    (hnd : noDivFrom p 23 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 23 := by nlinarith
  exact noDivFrom_spec p 23 2 hnd p.minFac hm2 hmlt hmsq hmdvd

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

private def primes110 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem primes110_check :
    primes110.all (fun p => 2 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem primes110_prime : ∀ p ∈ primes110, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp primes110_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p h.1.1 h.1.2 h.2

private theorem primes110_complete_check :
    allBin (fun p => !(2 ≤ p && noDivFrom p 23 2) || primes110.contains p) 7 0 113 = true := by
  decide +kernel

private theorem prime_lt_113_mem (p : ℕ) (hp : p.Prime) (hlt : p < 113) : p ∈ primes110 := by
  have h := allBin_true _ 7 0 113 (by omega) primes110_complete_check p (by omega) (by omega)
  have h2 : 2 ≤ p := hp.two_le
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [h2, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: tl =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => p
    | false => firstDiv n tl

private theorem firstDiv_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (h : firstDiv n l = 0) :
    ∀ p ∈ l, ¬ (p ∣ n) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons p tl ih =>
    simp only [firstDiv] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      have hpz : p = 0 := h
      omega
    | false =>
      rw [hmod] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · intro hdvd; exact beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) h q htl

private theorem firstDiv_ne_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (hne : firstDiv n l ≠ 0) : firstDiv n l ∈ l ∧ firstDiv n l ∣ n := by
  induction l with
  | nil => simp [firstDiv] at hne
  | cons p tl ih =>
    simp only [firstDiv] at hne ⊢
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      exact ⟨List.mem_cons_self .., Nat.dvd_of_mod_eq_zero (beq_true hmod)⟩
    | false =>
      rw [hmod] at hne
      have hrec := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hne
      exact ⟨List.mem_cons_of_mem _ hrec.1, hrec.2⟩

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

private def isPrimePow110 (n : ℕ) : Bool :=
  match Nat.ble 2 n with
  | false => false
  | true =>
    let p := firstDiv n primes110
    match Nat.beq p 0 with
    | true => true
    | false => Nat.beq (divOut p 14 n) 1

private theorem isPrimePow110_iff (n : ℕ) (hlt : n < 12769) :
    isPrimePow110 n = true ↔ IsPrimePow n := by
  constructor
  · intro h
    simp only [isPrimePow110] at h
    cases h2 : Nat.ble 2 n with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h
      have h2le : 2 ≤ n := ble_true h2
      dsimp only at h
      cases h0 : Nat.beq (firstDiv n primes110) 0 with
      | true =>
        have hf0 : firstDiv n primes110 = 0 := beq_true h0
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hno : ∀ p ∈ primes110, ¬ (p ∣ n) := firstDiv_zero n primes110 hpos hf0
        have hprime : n.Prime := by
          by_contra hnp
          have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmsq : n.minFac * n.minFac ≤ n := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have hmlt : n.minFac < 113 := by nlinarith
          exact hno n.minFac (prime_lt_113_mem _ hmp hmlt) (Nat.minFac_dvd n)
        exact hprime.isPrimePow
      | false =>
        rw [h0] at h
        have hfne : firstDiv n primes110 ≠ 0 := beq_false h0
        have hdiv1 : divOut (firstDiv n primes110) 14 n = 1 := beq_true h
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hfd := firstDiv_ne_zero n primes110 hpos hfne
        have hp : (firstDiv n primes110).Prime := primes110_prime _ hfd.1
        rcases divOut_eq_one _ 14 n hdiv1 with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        rw [isPrimePow_nat_iff]
        exact ⟨firstDiv n primes110, k, hp, hkpos, hk.symm⟩
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨r, k, hr, hkpos, rfl⟩
    have h2le : 2 ≤ r ^ k := by
      calc 2 ≤ r := hr.two_le
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hkpos
    simp only [isPrimePow110]
    have hb2 : Nat.ble 2 (r ^ k) = true := Nat.ble_eq.mpr h2le
    rw [hb2]
    dsimp only
    cases h0 : Nat.beq (firstDiv (r ^ k) primes110) 0 with
    | true => rfl
    | false =>
      have hfne : firstDiv (r ^ k) primes110 ≠ 0 := beq_false h0
      have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
      have hfd := firstDiv_ne_zero (r ^ k) primes110 hpos hfne
      have hp : (firstDiv (r ^ k) primes110).Prime := primes110_prime _ hfd.1
      have hdvd_r : firstDiv (r ^ k) primes110 ∣ r := hp.dvd_of_dvd_pow hfd.2
      have heq_r : firstDiv (r ^ k) primes110 = r := by
        rcases hr.eq_one_or_self_of_dvd _ hdvd_r with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
      rw [heq_r]
      have hk14 : k ≤ 14 := by
        by_contra hgt
        have h15 : 15 ≤ k := by omega
        have hpow : 2 ^ 15 ≤ r ^ k :=
          le_trans (Nat.pow_le_pow_right (by omega) h15) (Nat.pow_le_pow_left hr.two_le k)
        omega
      rw [divOut_pow r 14 k hr.two_le hk14]
      rfl

private def noPPBetween (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    match isPrimePow110 lo with
    | true => false
    | false => noPPBetween (Nat.add lo 1) len

private theorem noPPBetween_spec (lo len : ℕ) (hhi : lo + len ≤ 12769)
    (h : noPPBetween lo len = true) :
    ∀ m, lo ≤ m → m < lo + len → ¬ IsPrimePow m := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ len ih =>
    simp only [noPPBetween] at h
    cases hpp_b : isPrimePow110 lo with
    | true => rw [hpp_b] at h; cases h
    | false =>
      rw [hpp_b] at h
      intro m h1 h2
      by_cases hm : m = lo
      · subst hm
        intro hpp
        have := (isPrimePow110_iff m (by omega)).mpr hpp
        rw [hpp_b] at this; cases this
      · exact ih (lo + 1) (by omega) h m (by omega) (by omega)

private theorem count_eq_of_no_pp (a b : ℕ) (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ IsPrimePow m) :
    Nat.count IsPrimePow b = Nat.count IsPrimePow a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      rw [Nat.count_succ, if_neg (hno b hab' (by omega)), add_zero]
      exact ih hab' (fun m hm1 hm2 => hno m hm1 (by omega))

private def checkQList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, q :: tl =>
    match Nat.ble (Nat.add prev 1) q with
    | false => false
    | true =>
      match Nat.ble q 12768 with
      | false => false
      | true =>
        match isPrimePow110 q with
        | false => false
        | true =>
          match noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub q prev) 1) with
          | false => false
          | true => checkQList q tl

private theorem checkQList_map_aux (prev idx : ℕ) (qs : List ℕ)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx qs.length).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (qs.getLastD prev + 1) = idx + qs.length := by
  induction qs generalizing prev idx with
  | nil => simp [List.getLastD, hcnt]
  | cons qk tl ih =>
    simp only [checkQList] at h
    cases h1 : Nat.ble (Nat.add prev 1) qk with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble qk 12768 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        cases h3 : isPrimePow110 qk with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h
          cases h4 : noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub qk prev) 1) with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h
            have hlt : prev + 1 ≤ qk := ble_true h1
            have hlt12 : qk ≤ 12768 := ble_true h2
            have hpp : IsPrimePow qk := (isPrimePow110_iff qk (by omega)).mp h3
            have hno : ∀ m, prev + 1 ≤ m → m < qk → ¬ IsPrimePow m := by
              have := noPPBetween_spec (prev + 1) (qk - prev - 1) (by omega) h4
              intro m hm1 hm2; exact this m hm1 (by omega)
            have hcnt_q : Nat.count IsPrimePow qk = idx := by
              rw [count_eq_of_no_pp (prev + 1) qk (by omega) hno, hcnt]
            have hq_eq : OMA.S_oeis_a380414.q idx = qk := by
              rw [OMA.S_oeis_a380414.q, ← hcnt_q]
              exact Nat.nth_count hpp
            have hcnt_q1 : Nat.count IsPrimePow (qk + 1) = idx + 1 := by
              rw [Nat.count_succ, if_pos hpp, hcnt_q]
            rcases ih qk (idx + 1) hcnt_q1 h with ⟨hmap, hlast⟩
            constructor
            · simp only [List.length_cons, List.range'_succ, List.map_cons, hq_eq, hmap]
            · cases tl with
              | nil => simpa [List.getLastD] using hcnt_q1
              | cons t2 tl2 =>
                have hgl : (qk :: t2 :: tl2).getLastD prev = (t2 :: tl2).getLastD qk := rfl
                rw [hgl, hlast]
                simp only [List.length_cons]
                omega

private theorem checkQList_map (prev idx len last : ℕ) (qs : List ℕ)
    (hlen : qs.length = len) (hlast : qs.getLastD prev = last)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx len).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (last + 1) = idx + len := by
  have hs := checkQList_map_aux prev idx qs hcnt h
  rw [hlen, hlast] at hs
  exact hs

-- Fast totient: zero-pair common path + direct Nat primitives + match Bool

private def medPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private def P_med : ℕ := 10401851561705636221284813228580895845704768322117875607755226260630825169780936456872039185926704354240600574876990812823400075766832912102487739538866416281447007217404825182624369164719953037

private theorem P_med_eq : P_med = medPrimes.prod := by decide +kernel

private theorem medPrimes_check :
    medPrimes.all (fun p => 11 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem medPrimes_prime : ∀ p ∈ medPrimes, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp medPrimes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p (by omega) h.1.2 h.2

private theorem medPrimes_complete_check :
    allBin (fun p => !(11 ≤ p && noDivFrom p 23 2) || medPrimes.contains p) 9 0 479 = true := by
  decide +kernel

private theorem prime_11_479_mem (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 479) :
    p ∈ medPrimes := by
  have h := allBin_true _ 9 0 479 (by omega) medPrimes_complete_check p (by omega) (by omega)
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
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
private def fastAfter7 (tmp res : ℕ) : ℕ := fastAfter7Aux 18 36 P_med medPrimes tmp res

private def fast7 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 7) 0 with
  | true => let r := stripDiv 7 18 tmp res; fastAfter7 r.1 r.2
  | false => fastAfter7 tmp res

private def fast5 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 5) 0 with
  | true => let r := stripDiv 5 18 tmp res; fast7 r.1 r.2
  | false => fast7 tmp res

private def fast3 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 3) 0 with
  | true => let r := stripDiv 3 18 tmp res; fast5 r.1 r.2
  | false => fast5 tmp res

private def fastTotient (n : ℕ) : ℕ :=
  match Nat.beq (Nat.mod n 2) 0 with
  | true => let r := stripDiv 2 18 n 1; fast3 r.1 r.2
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
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 479 → q ∈ l)
    (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 229441)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x)
    (hmed : ∀ q ∈ l, ¬ (q ∣ x)) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm479 : x.minFac < 479 := by nlinarith
  by_cases h11 : 11 ≤ x.minFac
  · exact hmed x.minFac (hl_compl _ hmp h11 hm479) hmdvd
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
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 479 → q ∈ l)
    (hP1 : ∀ q ∈ l, q ∣ P) (hP2 : ∀ q, q.Prime → q ∣ P → q ∈ l)
    (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_lt : t4 < 2 ^ fuel) (ht4_hi : t4 < 229000)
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

private theorem fastAfter7_eq (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_hi : t4 < 229000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7 t4 r4 = r4 * t4.totient :=
  fastAfter7Aux_eq 18 36 P_med medPrimes rfl medPrimes_prime medPrimes_sorted prime_11_479_mem
    dvd_P_med_of_mem prime_dvd_P_med_mem t4 r4 ht4_ne0 (by omega) ht4_hi hno2 hno3 hno5 hno7

private theorem fast7_eq (t3 r3 : ℕ) (ht3_ne0 : t3 ≠ 0) (ht3_hi : t3 < 229000)
    (hno2 : ¬ 2 ∣ t3) (hno3 : ¬ 3 ∣ t3) (hno5 : ¬ 5 ∣ t3) :
    fast7 t3 r3 = r3 * t3.totient := by
  simp only [fast7]
  cases hm : Nat.beq (Nat.mod t3 7) 0 with
  | false =>
    exact fastAfter7_eq t3 r3 ht3_ne0 ht3_hi hno2 hno3 hno5 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 7 ∣ t3 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 7 18 t3 r3 (by decide) hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 7 18 t3 r3).1 ≤ t3 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 7 18 t3 r3).1 ≠ 0 := fun h => ht3_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fastAfter7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv))
      (fun h => hno5 (dvd_trans h hdv)) (hnd ht3_ne0), htot]

private theorem fast5_eq (t2 r2 : ℕ) (ht2_ne0 : t2 ≠ 0) (ht2_hi : t2 < 229000)
    (hno2 : ¬ 2 ∣ t2) (hno3 : ¬ 3 ∣ t2) :
    fast5 t2 r2 = r2 * t2.totient := by
  simp only [fast5]
  cases hm : Nat.beq (Nat.mod t2 5) 0 with
  | false =>
    exact fast7_eq t2 r2 ht2_ne0 ht2_hi hno2 hno3 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 5 ∣ t2 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 5 18 t2 r2 Nat.prime_five hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 5 18 t2 r2).1 ≤ t2 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 5 18 t2 r2).1 ≠ 0 := fun h => ht2_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv)) (hnd ht2_ne0), htot]

private theorem fast3_eq (t1 r1 : ℕ) (ht1_ne0 : t1 ≠ 0) (ht1_hi : t1 < 229000)
    (hno2 : ¬ 2 ∣ t1) :
    fast3 t1 r1 = r1 * t1.totient := by
  simp only [fast3]
  cases hm : Nat.beq (Nat.mod t1 3) 0 with
  | false =>
    exact fast5_eq t1 r1 ht1_ne0 ht1_hi hno2 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 3 ∣ t1 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 3 18 t1 r1 Nat.prime_three hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 3 18 t1 r1).1 ≤ t1 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 3 18 t1 r1).1 ≠ 0 := fun h => ht1_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast5_eq _ _ hne0 (by omega) (fun h => hno2 (dvd_trans h hdv)) (hnd ht1_ne0), htot]

private theorem fastTotient_eq (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 229000) :
    fastTotient n = n.totient := by
  have hn0 : n ≠ 0 := by omega
  simp only [fastTotient]
  cases hm : Nat.beq (Nat.mod n 2) 0 with
  | false =>
    rw [fast3_eq n 1 hn0 hhi (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h)), one_mul]
  | true =>
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 2 18 n 1 Nat.prime_two hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 2 18 n 1).1 ≤ n := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 2 18 n 1).1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast3_eq _ _ hne0 (by omega) (hnd hn0), htot, one_mul]

private def edgeJ (dst ix t : ℕ) : Bool :=
  Nat.ble 2 t && Nat.ble t 228999 &&
    Nat.beq (getJ dst (ix % 256)) (fastTotient t + 1)

private def checkJ (v dst : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => Nat.beq s 0
  | n+1, s, ix =>
    edgeJ dst ix (v + (s % 262144 - 1)) &&
    checkJ v dst n (s / 262144) (ix / 256)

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
      have hz : s % 262144 = x+1 := by simpa [getJ] using he
      rw [hz,Nat.add_sub_cancel] at lo hi out
      refine ⟨ix % 256,?_⟩
      rw [← fastTotient_eq _ (ble_true lo) (by have := ble_true hi; omega)]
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

private def img1194 : ℕ := 259418624651551528305209425276838035475723455229715407379530010071620280772129246639231150197706858677653016444641
private def img1206 : ℕ := 261306837102019849659718788834320598405682081522691259702428518739059281912989389082356790944785488501325669650081
private def img1216 : ℕ := 291809357991911339191774481964589582032672577302227832278674911884052471936277366218423803210942875458926147766686516182182641927550002288193
private def img1225 : ℕ := 5217699290540997552118101001752277967983613606813622851368512024348480206358864561825883508928177626930528411705623110566419849844635075869727019540913883313
private def img1233 : ℕ := 1895664410838703299472573751309887377169978704182801554013986217770298184951303604180899237541784650002637418802281650524271284843583418707280760200361194708831393
private def img1241 : ℕ := 1868754611413005841617136138583313004413144652709076363807735908645260943528739498873603901532181920939644702520087287651964834956230601939270809764908931748252577
private def img1249 : ℕ := 425695956215242932988649748045978089270386726920694114341252922685237962006705951329863707927457914145725235408673678998904495312634018194698531456970684150870737983889
private def img1256 : ℕ := 7823228082194488223674566159710772057462170662629785410015787046243015408654455113142510611564691359071185981551475148547272704273362734417679674212191083471878325997045563480189733057
private def img1263 : ℕ := 1969227889661850812691919561331501915211648570046809449049390747191410243073948562870318210022281440252028192353926224375161400244386293618974253123699588617846671220321417777905570802862341
private def img1270 : ℕ := 524767244538102100808729872574461080276077371809720983708744416912804197388234817661507029920321137207524060291662587284062882867469779131697962608116931355821913818500114516093146794941263147497
private def img1276 : ℕ := 8772568689279440380235640160600903350535594281003600785387828300839118614256476103300174337213388734904659467593317584506305753026470772655672686028780428215282910090164742670727830271705131003450866919503337969
private def img1282 : ℕ := 2483571559158473854828079446153046808652445105555342968149960627364789315931321916447973768846290392721487128970649704183461764556075756241845986015916528595576375788315633902530685612397850518121207188082168634311105
private def img1288 : ℕ := 206128901649637787709247149072256621067387465815101374684006746907669457216194324017530911150361171294933523284135938093065238292250610957572617551229335892243607163987514034799598311176821491687925483744250438559467808177289625
private def img1293 : ℕ := 11209271590252545498366335266465250768325727201037755024337758385667258176048013572921699176238659606748583454309015987402284158520164185378843445097331985523314007014826349507887340143695922226868669961263047673105579138879308340360673809
private def img1298 : ℕ := 45710155979076837253761301374429261990499028853792361013971513980201203519159579247174136290141705474118125770715719023918625364715808816662578802466168643046752693947097000746139069608447513570151731830733530874273020254595707286587715853913492139415257242977
private def img1303 : ℕ := 11999371112400715275191681755470530056787032112052355346419127363265971151075278326347225382667326318761147862062431218817739409858348135461050653579894509033743497660985250461950690080604286090735411633355980084693917626043961856307846967159192508028617428218185941
private def img1308 : ℕ := 17072530167416315463197613966582679442530268629423662071748167770377745816907008565397912680881764974092562402732324329553639831686939261978612272162055407007892500835501467101530421664457167887511235872666357120028341483032496164368972899177062925943111358491169921
private def img1313 : ℕ := 15958113665538245982918812392770810121567236552202170747878018842034127039391044119663984795642336050697963488034404859815301583096093760428107002393559626189626093793559596667570966837325996470834635614798376897701878768422404059436034827418065583028643495014595137
private def img1318 : ℕ := 992614078360390474516283500262743008001282098181638344804888581958295209210137260463947059572101115660956311981000344467137577624344496156909216916783800071157360836120896637594372266431457377268357176681930770902537871417340902661244981739587479657352683640773359706485055393
private def img1323 : ℕ := 288592602225373905018901369916796918326377972189930704892080105346309894478089399698176660225933831444939365727750785128137106975488084709553643286584193370590285181202344521230154197810022685562878394991251291749857338169546064698126393839911818699389958127893414852487232658630117
private def img1328 : ℕ := 267045867788688555416082636924473294942565263361002841307115182477323929534506829457223650129561055389556889127245215409990896866725857747413911792118075453753030372643778107322817853356394915661081128999080292758286584640191796406104279538869632282731355368602152622610431904873985
private def img1332 : ℕ := 6006741207227885212798334332460148255197963530916388977082076475107072323630677839175350835575930630461030804013341588603747245033434366585592442705358165718296080967425084120837379630765083616079479507612171471474156909117742745259464939041986527773880743042077512615648023779554805490094965028385
private def img1336 : ℕ := 1784120706401704336662196655454678787705316982920592536249492057025535440134639899538069436097592938408510819643505226191664896370933565517616829627175381421006151248269237587493184331780168756596599993060992273726893294397434969312848699242489706764653869083846961926756294555622669637623973528010522177
private def img1340 : ℕ := 124930748116335018036221642372980773279914082481986909713626178947011780289156619380796468971281491618047029987536999515822326660246220621921625434072082540134010532386986078255297587938955089686513249397945513524972821567501892287717996930118931653965548359098916145153880680182077769741700807701088922745321057009
private def img1344 : ℕ := 33101223422027905655357158434555796233203330301803396214204216085554663484612929729746049805207037006110831548263845659309135288492347795397883601205969302682457310935495757504070562914295123736160357005078835671128510896636867612090215218097963474626108649045388545303434873846507966637228208778880824313373833493246081
private def img1348 : ℕ := 612279083264436748859555574541868821924787937740561235472370886672497689234025923243344504824471209782043406797095463582830434072280088282478732226849134963520090806435839843883421422910432958134804360181842279777541752395409739563263691931152364286104522812606629578956466611068281138926718558496292320678936498218098393233960504437181
private def img1352 : ℕ := 139402737742117569993484395320593969220351014737071794261039996101474075196253342174679381671876324824429676498788735589888157360453420661966348251099201897778977586286026855013763555636573043588754451483889621544527887578167853194812087052516129319754218899273931957167815394483763399069371834395651804417541081401322502616186136774226254753
private def img1356 : ℕ := 115738257995176102123508920876288205963149338563560732099897955454388863956273944813035322065521462339004081286268493517399600827356483547763017594326923529597391743699264271145933076657872526326740517429734565058971912622018875895131854288768408861829852681276381591064139450256174823043620582157640435831167031543582665466009617207769987553
private def img1360 : ℕ := 113523488817736805896385170137006175674867999091864892015612148047422376306121170253051861360710932983862570386878591002130424873069081153469918092586343471274940566416345906865134246909134504598380261127435433226438422555552358930083156846568063344504724104131873530573785106276528595428259701630536799463715139466105262033710073971648792801
private def img1363 : ℕ := 10878977873443671904451206851183263431042954570539731446120794312151637288680987373378434985963669194053660093916018645950143610583015711884994225142747591008281685557054506247208527584577410064416464171689880511639939201686646272071367165269489582292587306084028176570747745997236902547579869627062440267474494108740758745395561066189486663795227258673
private def img1366 : ℕ := 187446779553995345882443324164314936396979993434974661568986765577397660082257678382885721337641115372349124196698730412820308199266394439790152424195018259845988612656098250976715844779718952697183260361552462967298498225087668177084385800258494742556007800423791376105594077530652843961562079181488004867074352922164811147055662441252971255048845848134159617489143633
private def img1369 : ℕ := 2783138975616041602646464448062724218426634134408619312082868313230095098895521789549084595282430921838583129616813384089781643036862081892677690139990097873463869127687983596940559371269625082937192596375933281538726197902149182973474857580695903768387926678180067345974481952725486556991567139343045661815497738811068091737830713654770661270629002551269455461819317977339247714402945
private def img1372 : ℕ := 196019603891387525626502242843136863142810893028250281032915568193437866782605728059427101462633538153736213538584538328181653310614680660111589693744736185254518757111853784477831776950969757216192410548493620474517999237676719448035020127440055831927241283293488957340788391161621895807327253020784461265642357198936401907468224489036156413622378381929208345114301788851812313620782560313639265
private def img1375 : ℕ := 3713078317599730495516204611239815063875151847440016517218534508587391797087524830167234763444742915385671734480085406403483276436977109628829775318650176837817617937999703831506211933411593443906061619406582419441490732216082409850062745861402263055816273703141019773375417407958172028148209360807877162476221103081161255624135044896043515407586170655843619085140138405552385554950305209652337741905443334422017
private def tr1182 : List (ℕ × ℕ × ℕ) := [(21,242654678582548528171636489132735059209860234931453292370692895617436495942828786411749752187201837647222435779969,17595557227101620874884871444647913295282438340610),
   (21,241809137887610213496931906472614856061919587204825789289297980342979573282378215475200111978780116075694261562081,27883024705221932896234477656062981368488902395905),
   (21,261734255654220908818358903060854000418170503641251342028751585310921616998671475136764449067445164938301760892417,29338861696014956928185471347345734707000409261570),
   (21,283345276662927074521505347993663421326994792608402112749886328131500288062300927765620179105169155001656518403233,29338861957012846129978138805499907883790581958660),
   (21,243950905139145676810569726520128374398910007734811388625515731934492235800031876482744238699059867061953499519129,29327510875666434342617146303432061317919059280640),
   (21,263547093222292107638485656674419943229818826252990885181735265633375924431319543316420059903610404172274856128153,29310383817945747061581519350805455152760091705345),
   (21,259733135861143212478406572715357432985190193318614445705083538647460756493110728512804099705637959070332384219485,29338906383600765070374339390073174515325155344385),
   (21,211635015910944330639441089036313722535321724147004577449333919289680516047542785710351222215812676625993736411649,29338861952240933242962456319967011504002070478850),
   (21,218558381942085947346589197005277830840749636320471111207679295051740199850562893563841183553040799822625731012865,23498519793901829125106605746062690952369563500545),
   (21,240061680618119308778344745540633277435241263599878130928264106135322260355370199236112250470765448753174828845185,29338794968006545149291616874106308980403721142785),
   (21,246130369301908949884126938303720494831160306876569467143397873175374020465752526023934853877213194636255889230281,29338816657263053058685342758126662452668006597120),
   (21,201508059010777665087940075289361933593315659942095369243106354500133589403283379484989632845941830725304611795393,23424191585411148132036314349276649725395076514560)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1182 : Link pp1182 img1194 img1182 :=
  link_of_trace tr1182 (by decide +kernel)

private def tr1194 : List (ℕ × ℕ × ℕ) := [(21,262664131070065108647020841050409081766405037305415204743439530495349932704373136138236740608219882998546825522269,13267963124382279987303601872842660624264895792900),
   (21,243838251049871480311102469227359378431969256581642877834818303544957088914695307657995771763217712197700034004737,29333219084467039426274857635334438772869433655555),
   (21,265731448522214406243932694876847693880884137643900048539586104422564334810756047352528010996794566330892335484089,29338616209852758881247637068236638553772508381185),
   (21,244430172313495649958076404116238965439738305372001517020205707857569632001043435391614286402488427942982673805599,20575627850111867716473559274745847580555930108160),
   (21,262382425204530629205179937523897752716122358011761947215642179137285868098542683269014599614625808116681052290705,29338839043750103457415104086969748602147649749250),
   (21,284205166130252212547933908364654500730774601410928800217206844613877589865756374338559035865189636471798892890289,29338638513648535885143356535793395228076799558145),
   (21,219094017256102470579348615759077664389421611283272211509013600545815164354953907765954265584332461803393633249057,26415947623657352750734337218563588023644649030400),
   (21,238427278855343165969081222925560854349891407576495829863422239940034205415044899165435844515817131793389771324353,29333218907167983977534060029772513916992203587585),
   (21,257403473538395498756734131381004921985957159104042242933884597923281296180976805316995677506930490521364561430813,29338883996762798440272082375524155722947983639040),
   (21,224195061134858235394199454407901030430171284088618281640862064452369949503523534827052809677579091521559978079609,23498609083322246999405024006544569978728466284545),
   (21,245895663799157793358153421691996380435016641536814654478849582295405172201426978356886228354347258179818543678369,29338906384278671388549307775752422116866591752705),
   (21,259418624651551528305209425276838035475723455229715407379530010071620280772129246639231150197706858677653016444641,26421634139794711323855952932195571603370638575105)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1194 : Link pp1194 img1206 img1194 :=
  link_of_trace tr1194 (by decide +kernel)

private def tr1206 : List (ℕ × ℕ × ℕ) := [(26,315742648007953322722851100777742009681801062447115895687711703096768947512750931240340925542716709863190633312543207208424448255302361706889,40261920167050974243703912508238243684757563958109985826931200),
   (26,280924039258342515737465668085790077954464841882935734753611850203400810641683907024705154044839033051522501970611572639704275329277806017329,40299288342286805947301629046241304110381480059700294109626370),
   (26,308276528180376664465606810332280172150777345739113456307592914058706034533864061500534874379136249075860401369123945167656724881205667064629,40324520597365270383863718721972918832335807109069456866934785),
   (26,268480604705988339444686626112254067557271637379908414937203547900348604977661676750263764893432641732279109832389654732883359889944737514401,40299583735287673588438173623231877028476557967328398838727425),
   (26,4304429087119257372946766792502484086466436272852934615596194946874642640286982256047640309898616490209553652394408755297715000833,37098163194343456964759587614789838990683090857804311134536706),
   (24,4453522353067432838201722537636150709598307395281094808977307195841665723204162518936995909789366460507636364271987302109862984601,565115992660552606398468110373834314447875829093753815041),
   (24,4850197173835505466388010272864931970066993810729763030716928519544678163234741445350994018073785527601622519488822844985029468037,566071545769103473532065285895233020246767399372662638081),
   (24,3946846581219647202741365813335569115659775150386492355048582425578282816656403761131345407149925901320774416579817239202222090505,492606041352403860933917797608485000732190787305418065156),
   (24,4312046826266854428014735133244805558971399387725440518402192936381424614027978830834755745230069127039546523754965775354958228513,566073426767650688060317480466305606168771328714479960581),
   (24,261306837102019849659718788834320598405682081522691259702428518739059281912989389082356790944785488501325669650081,492225172535802726339843966530660057597161649345642299905)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1206 : Link pp1206 img1216 img1206 :=
  link_of_trace tr1206 (by decide +kernel)

private def tr1216 : List (ℕ × ℕ × ℕ) := [(29,4738892373521099918644098322615956448806464439670046925140509483640313630080187014307009570891025363348821306000203496886765261941467783410309913507526904153,190514094535392221284369778933825545536265949544753219156133454545921),
   (29,19726918696985272076028753171460224930960386396505825486340870381949389996173672839471752360369401958154711817677803792376183584117294794249275728749889,729713436040618841212126353630485763606223804667476858880692706214147),
   (28,72365212195295858719063935741413409108539169197745828925307867367648397597871466250075912008941181525236286667057691305782257906641366540821497521,2222292547066932191518250939937224666342722519620562242936431116800),
   (27,71596961886948865431930138815438573900022537817397423729730554510439175213410416094379373441325862352514341802976718067385695109559244143453302913,5801166022130784613113586500568913932910554834948152027009778176),
   (27,74630327185748353879020903351378576390098946111850678664587978476392444855242465448021104614391597298969486286310421259601703004629012668305149601,10736104239442844584576094510032074929055086781286848885160017921),
   (27,81821954572626572269593034344210899881208365802313044088454240235089982767684390573529369594419843942864374307898469574618068607786412391501436137,10736022467399775062606814031888276986784551859151256368209002501),
   (27,89010537679776408942704459152790557926738051946150127486962140875224170844203853651712735878741782809350473293282907382304218913393268938407964321,10736047771294943968577126592882136606731933228008142152623589121),
   (27,69982748296228237415485962543182248464138581372725940907944573635732926104671529284622837981817391309653718257253139730676018289976371869837972697,9900508816482876480318411731517275167824283360278382072824135681),
   (27,291809357991911339191774481964589582032672577302227832278674911884052471936277366218423803210942875458926147766686516182182641927550002288193,10323095883746289670314334311410570646341657072394647069450962689)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1216 : Link pp1216 img1225 img1216 :=
  link_of_trace tr1216 (by decide +kernel)

private def tr1225 : List (ℕ × ℕ × ℕ) := [(30,2026727388904741191575503732912002413070969859183324931466962638308117748820836129634046136489449111859188310178516809199756327386957095680408678569147245787390273,200827390761379934720897611069728724872643026784484320278846845411984385),
   (30,1564863684485783315537108436451020996964312126054159844520606486585674315735829249699344513904845108320429939254116170298436456046091229167392894338047198556889313,173193762175929590135411355850866348637077572396970487435917591346546950),
   (30,1679204209342304795689656619796709878403617436563920114940408289870245546841540788213795513566835373020939377722235133936969762934214503717690131078773876986246113,200908376731579533151752730890320543534076216867992960084541533348888580),
   (30,1447667602409303633069721609788669575730005380320927410768557945105259014612584424843745990650951626512759582272083658823124061621211547675453557982328926083773185,200853509853529950018121244633459023301046950183846089989792460215747840),
   (30,5532050874009846574886327483799143473433161523889049048571529880276590351954390277115640329697322610007180762324740788824190226891896965357009147123946261065,124989166507120457014863454826560021360352830638076912732185791756894464),
   (29,5565989085744988596319989662912454821070070399176991485027468653774048964828394657511045303435394424424522719774064565718878271482491240531320411807008725825,756570951668324241438338618757545654753626262874219350631562859055616),
   (29,6063019652352344732486340064775403855921922299478859423413191398878763369538742632791942032692969030434846860768992714265597359815916048956289726843564889505,757099158631298484150158978270324744446835405777044996790396605563136),
   (29,5217699290540997552118101001752277967983613606813622851368512024348480206358864561825883508928177626930528411705623110566419849844635075869727019540913883313,647892748295258896359793271037490764094822627372478467724018268110851)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1225 : Link pp1225 img1233 img1225 :=
  link_of_trace tr1225 (by decide +kernel)

private def tr1233 : List (ℕ × ℕ × ℕ) := [(30,1883061354101624781183867200249030607272065855504250846540743465571787278410337779245143977664641828974697546416002380796154686820406239111233455953874020748018913,200908270991867527555393780139544487358994817171616846119955755234951170),
   (30,1555308102556693837534412508176710794065721590219325743425313052363270739355063266073980488920615380054756218113257047711163827208904955816193839886864927854735665,145611737047269644072550952084545022345513640923455362046246017078460420),
   (30,1533889756411370083652415057666107650728214476403798033021657341302130456182186131646980921801220292969886593469406706176177963727562963947800292967960363697221937,200664575490109524825780965282605196238823972116951923647953368745771780),
   (30,1641530287458498741256291661421693668093424958514895763672917178982175760971192338149299361946327930138297494148909156036284714865664287087121003698840692242826465,200908166519866335482954306267394536326382833607869720447534966799204355),
   (30,1635708947529223281587554942709721379663337450895049906079113798002018035505294811642164567785274521527888838203840256884267790885575294151069167217847167743219857,194033485430534362716096191809622075853626270409495437537536994468823300),
   (30,1696338814694448910786591915018759547045318287895539958861118285019319185912246463630730135991705913615410944840321379866808312896714085349738466124423608322535921,187131734563445985867036842266797096387199050280698432257002967717118210),
   (30,1764547476193084525579647143854715760599617602665298420750105397519348665398949347542278518049285706444466118314761131575809559004055770710292984641744989417931105,200827597681964851754535040039364811825287560244335995297782470928039940),
   (30,1895664410838703299472573751309887377169978704182801554013986217770298184951303604180899237541784650002637418802281650524271284843583418707280760200361194708831393,200719652170034227959848293867520596990823477458695773449167821963723265)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1233 : Link pp1233 img1241 img1233 :=
  link_of_trace tr1233 (by decide +kernel)

private def tr1241 : List (ℕ × ℕ × ℕ) := [(31,419800598525243699857157839367913943319161522938188349826032911352208720258927211014685018570026553082383493551488823101221811147376885692041611505615231878718548113889,17862531407434682519747890204149028812651405743923133133579745639071351045),
   (31,378993510197487752797279655141804571269988909379958572073778679411554112370661452943847385321085194205749800484067392173585089750418631649087313978770361650167670929729,40845319678227338248586477268185181874335449310748806896362124264570356995),
   (31,385313524434750006735608297269783230803689810006072682621575369130861391613267963173649183852225234004354201503215260608545246631082117777250648052950304708797911043713,51349535185451203942697305370459300621690165698928898646458781522790057985),
   (31,384975264605132636861312769783801092588162373109461704037300356779253702493575039998098253220138386353655981410892565827346868859218228341804143673730503171173559600521,49651975081595699459562808682113741150603001032324598966289202530538816515),
   (31,419800480231015748412304427364714973270702404890334933210478522611861579188137992777523541857964433562521757179222174238595828972885956698995584590468837820377705253777,53206293460100825468467851383276789814986209143878409864265951420374124290),
   (31,445807785937104549911171229775558939003711276138494968793967903559518567414015294443408142098470098691598631231716887238678294079819890853954679423533969850183898664817,53116624683241972152945416693518922939939836817153395907693427292429812225),
   (31,1736374113531121367597115075098139092479647786128375039264183975945294752257903377396409734103676990576907749829907351930257770068558214864122042994685584618074817,51432544437528296077926471471353354433595477777942896999212583266531082752),
   (30,1868754611413005841617136138583313004413144652709076363807735908645260943528739498873603901532181920939644702520087287651964834956230601939270809764908931748252577,200881522095609765305075082207128677621840283610197102483129145414190080)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1241 : Link pp1241 img1249 img1241 :=
  link_of_trace tr1241 (by decide +kernel)

private def tr1249 : List (ℕ × ℕ × ℕ) := [(34,8412459799510842286334818784233994141707016069862079197723419628837195436991312772151084739471554623904292897048460392283450840005733539984829836989639187206444924743326417444483144369,893116653488175940024679744969193121686427972495594083982309987260457990762987521),
   (34,31584931266544317157010188733631188908821602855885541572433488286847303326788523730173354124246897454470977978406077874034115332670417381149310809703979184370345566326017549960481,507524925512276389265727214283067349634499238598743831576133297342559225859866889),
   (33,25596070140085557968662068035250831527161840225269208336977608832164441946926801134421217775767559814634982657697741864027915670200759670305345759573578181960085586386984762632545,3137750984384872664945537958676612648020175680663040887265626448161860448026883),
   (33,27816114571564261111342824099917628614815530280098168038912251171486201745729967178422318704313737506859985994843444011721467837002781506698888447395474489014397789162997174010241,3719407625497709784702651091712985908049678482050631343899796826423269206788098),
   (33,115297762191414306408944554117601314293552909544363368524532256976815419033665572550179967501877624815031592840033658364476474909555491358595618348601817946034970444498756993,3600915793891177647672329223821547806874763029259550442760372530907537591239168),
   (32,102422889609524433511981293311930737217954895240589735041089220962251221197360030893104538978092731263291188918325098140782592516534597391491788599864085186601176854996219425,13619071914032558147202714179083633715215400422826253209212919382638351024641),
   (32,425695956215242932988649748045978089270386726920694114341252922685237962006705951329863707927457914145725235408673678998904495312634018194698531456970684150870737983889,13615524389555665374689653911136695246648385781155558838747184158371530014721)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1249 : Link pp1249 img1256 img1249 :=
  link_of_trace tr1249 (by decide +kernel)

private def tr1256 : List (ℕ × ℕ × ℕ) := [(35,2004513086013069601096118470028503180075124322850366856069504003678030011714329086505176797246723459624002861977232760944337699696028500415917251847111677288381803822004573639257008728469393,258992642789820708451503878849737172880116160081212423489475794714694143208499448065),
   (35,2120156901979590202432155174514656120805674115388326097505230610941097338057818738631278224291102892263269587201770776261218939793481211279346981107896028090955674219085298328434544000401105,258933472129368464770944931012590490465652591992720897988298608352016766431731646465),
   (35,2271969523683809453489255910433657473351394812807854120181639615924658561389128687999590509042068419588986008011283914861556684965175358652323410978240223030366041610899568890301625270041537,258992638718998223376919257153062532854086093278499244641989924720693396445914661120),
   (35,2109755145323355733407436529257657302517618103320594003076103650677064001756479976438585149937510765167185251028240694874028753229699254653295611113344744915990769177604861298501034789076625,160370900654059959915056272401181739107955192435146498577681762750636147475800066050),
   (35,8682821986369178359626783539659175568489023298935027167677520738086446395632360081911073738569165601775673517896834522971306481427483271412909284958023173130495785435705417600749310809,251313889035074761398817698803516558953433513414059382450001503503795606677228945409),
   (34,7261744506068721170647999230687039274699389604225713825267297801877389755617640374367984343320419496639341907868634803934847960384343732839566434166099691157075923044318324313700992193,981120901099030247634392303591870318955679102764311499510317875124788563242124291),
   (34,7823228082194488223674566159710772057462170662629785410015787046243015408654455113142510611564691359071185981551475148547272704273362734417679674212191083471878325997045563480189733057,863476138433890665006287447028719236441785704096694906134958150889890908511207936)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1256 : Link pp1256 img1263 img1256 :=
  link_of_trace tr1256 (by decide +kernel)

private def tr1263 : List (ℕ × ℕ × ℕ) := [(36,542651791766254423100792585735571347893742803194639643870742135980335898935306750649742684420880714015071037930059628010675166239319212705290942710643753550365053170325998075378861518695849826435,66302205712297110254269503062836513195752272524349965848184977389243204880478392288000),
   (36,550814145307824194257929734383374612221152181688418721115790484357755233636159808408501784348498267877384816868306201967663921292274254613511198368726795839012476688825133199868167241756429281873,66233908182810004146471712158088005808448685199996192603266270097222882002178366636035),
   (36,537340714985697960524901124280423777207016906550904993181864489969311100148129612526035799249610228615146509592725186131957847296270588178169632564698053475164823840487178992467104533841774408649,66316908643959835872682655177233035141988521438299876986833533192771608367996931866880),
   (36,581254105175063554704231614435911876753095556147028193839017732003590391082280153638337809248710717052234293335394634576581667744049778004851102557827797008198528308143118779891340959154366089345,68214193756750060091829795207005568302085175385315071235650354943237592048097258832130),
   (36,523973860142966464573904949096491732040044860475285111043981486148217473651390125418719666956293489492636779885461071927971761110298631186229973527076710171085164958607033242977601503250773999489,64374505376046409855421636709423138793077207996131068725472286552999186502743916675840),
   (36,524080823346501861771313389842780366127237706157999670596990388211347803278246219074938390550710720504914357649551365513475119789119690068108053931165347231167305287300137971875717124020322476293,68206783873113515169500536204983352308728193813709786534208835394544480708719332952065),
   (36,1969227889661850812691919561331501915211648570046809449049390747191410243073948562870318210022281440252028192353926224375161400244386293618974253123699588617846671220321417777905570802862341,66286968506405796039433485305313952773862482584135049415035952609463259875429371087880)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1263 : Link pp1263 img1270 img1263 :=
  link_of_trace tr1263 (by decide +kernel)

private def tr1270 : List (ℕ × ℕ × ℕ) := [(39,9569584578220549970192209184418465874303880482944790554590178339803899279848309742720154743087898942492977363342993188655463025618742312818372233966234912950902002155448127429333768215555218686787085139016194857,1243238038605322118954300208466638244727978755780693741071064658985544139119727158957191790596),
   (39,9083993371239677981799701420098896951397212064975484253260385990081855124792409018073604332362979748619372335683772416252805311653204873428843733963674837221326687087229694615827563485399641534667798517834348065,982631215580624444213207255709516600326175559238555989239426804879475148075167782377428681731),
   (39,32325710637614676116008311646702494994186974767784420591733482456199363991436656419889007232903287521211172027665616611883433011641876051544114210146779849854233984582517214766637737749940165818697963573761,946975109313092421910658466511349701613624557327866386797508614417644251063236918711767467265),
   (38,132282946352198581206556098989356642055262848149177458745549766125984078558094161293922804160633085158433407786249369795578376070829839608122194797738765782912157022435988280463552558847982410934811425,4472498007014607425730408295569765153670923681015299791170840423231534726948564672849446656),
   (37,142379009763083436528891211695447013406976951546057513396530965045850732134023342582696580958658875829330128525216221541937269192066410157897640707025652896986782974464253426624654116904754135715572701,17971881355253160298485238575162669091332502634284689012082359210212212712953555009602816),
   (37,524767244538102100808729872574461080276077371809720983708744416912804197388234817661507029920321137207524060291662587284062882867469779131697962608116931355821913818500114516093146794941263147497,14986013912011943197878347933282405912493225105582934679608327215201491298536651105764096)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1270 : Link pp1270 img1276 img1270 :=
  link_of_trace tr1270 (by decide +kernel)

private def tr1276 : List (ℕ × ℕ × ℕ) := [(40,2547198475087660236904465911180931929765582080954305556037545900446374677553546577855285995625751830185456042400778554032975446956611357613986238050974870164977161823322046643095751769875327548986005492014791755326785,276616773068216017540341934907539789106781962721355864463596446854542250483449806901855970722560),
   (40,2368564034171047055488958890485726687994658110975381891864449436228795157216495532347416003418089282933094990693835901841968058040933046229007037138353815083898775587421836952356381896016522931470092183913547648234017,276387976047599598556218769022001569471938212687595756474426058640542793078991076870986538353665),
   (40,2416326098976050999828198343116267672998203647531872742538406351076132478528118459102123040752172922825350597607887482938157242469679701483231277649455855105119320467298656633429882079266199270205058921297106695382541,326614675280429381276794376470964308476068561255922470207501071158298590556488412242195830211840),
   (40,9933501287184262348770741109590237641093312908826606313777980132722595224277489501397067212575520706523117930328172597224684563199999422389649932234158499280306915520817366437873066867680363958440603357924325377,318238632498848088623893025017882835817261660214715518634483740191865669955085072913639152026112),
   (39,10731960791307933566680207182061433531107893884531412087611453013505298787914661188743116296496111469452359540847788522228503670796004933002675360776090499477954698287346125488028690310911365392141120128446402417,1243245001138041392678099791482063186031032655800393672781655214573059429741458400826737623041),
   (39,8772568689279440380235640160600903350535594281003600785387828300839118614256476103300174337213388734904659467593317584506305753026470772655672686028780428215282910090164742670727830271705131003450866919503337969,917194374046118887707359740061246475732235626509111161963274441162134431910701029268870858756)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1276 : Link pp1276 img1282 img1276 :=
  link_of_trace tr1276 (by decide +kernel)

private def tr1282 : List (ℕ × ℕ × ℕ) := [(42,220700681521422814865247361862266741314082471594879080797584874993448995612430667950545584302798695628111105617725431136844144710276119010550361388821396829932171608856738373469984850044065490979897555608001891652675545027872617,22505027683144045088595090759634576109922422144655008056879668674900903753830542193127828656300228611),
   (42,843152379861200129702490980993448502248325117986229519985339030913820564581349110259276298472659294578045367144265853214695150393803170470448841886266638353278401494298912008232726738119723929499912443472922656726359237953,21951865414150426032770046448506757266492491651928516138632280370885294770396574039026533942799238400),
   (41,883615416657697932848336837214806117654846280408848356075180753829832679135747766510571610151725557205615201864608078611243596196922596608764708206774927300542153979341619998979840195424535963447397821983685446781559403777,85766128702196109681532907724308229946209919170073099467562284409382285923579645576015443705464320),
   (41,742635400233911208949074282467033385633826980741579072177995458230786284166701679600091087368150702267212062250711111577474971768186107810876379525204064344106808837607488018839967522095278839955035428498281167731946716097,85657693578097263761272225784374891586542383067455891286263796307045226883189610193456938248175620),
   (41,791835229626563338632618107809967608792783359144791846027287956836498787010898351312518461963816884103702299787288099786394608815396682958780449723998204075405399677924516331649662778270701502277972023464518430634325350945,85766128831509841638888196234717768749937423909116698766319949520675872225973715637601427872285955),
   (41,2483571559158473854828079446153046808652445105555342968149960627364789315931321916447973768846290392721487128970649704183461764556075756241845986015916528595576375788315633902530685612397850518121207188082168634311105,74952498143822359839891821510294147952964072056468363252607652316518917142479659241283165455123463)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1282 : Link pp1282 img1288 img1282 :=
  link_of_trace tr1282 (by decide +kernel)

private def tr1288 : List (ℕ × ℕ × ℕ) := [(44,12058614600079271836174779537266795513368654105035481043929933329418000875380370157323341178054718029330627483138065892209047932438019394155621757415915104872558577507489100215700355575499682618539339866559143417165076025182911569213031329,1546846217635949338289936071737795712648048052677165799317428849055921435343821779314208990973347045180931),
   (44,47281077429214178601876403946538021883684278262210186673140708468133601526130507408145073790158075578806318042347168901792545278130679615481867900570215717482114378961731958475600704478811658014746959793538536851946919472300476891969,1149012096108692375466894723973846182238701890753367555344230647781202547936331282449165699793758995482114),
   (43,51108557454766950249252776634633819886264213966307355035641409298403472553606556415956436055281635437793165863797592244857691676213718904136337095903037505662145382772944811995777756167892290360593046929487910363942697734614842372689,5896369051761161054724169925981278381006786581616294218014354080532174435555120527007421502450917507078),
   (43,209555699115548795132441509511347579323033964720368768957908754735924190890307592268672371405364350739985684026879577047879058131667766331991440880217837953913832045448409459244355466981693691782943484151968909706011023333680761,5761302030843956045082702355429258481847746741711285209395844935580275447156914372081306473037574504960),
   (42,206128901649637787709247149072256621067387465815101374684006746907669457216194324017530911150361171294933523284135938093065238292250610957572617551229335892243607163987514034799598311176821491687925483744250438559467808177289625,22490016746585236371450956702181726744039205618669468458872525171461772517429550966309045427220251136)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1288 : Link pp1288 img1293 img1288 :=
  link_of_trace tr1288 (by decide +kernel)

private def tr1293 : List (ℕ × ℕ × ℕ) := [(48,48919604097939212174373095407800957825679583063027130720428361358110339669999025474936762786984949169282706906563910250197155349325118992097444990431760467748985076353580642567590612972058561011385019525546774894258487826985304204268691972301489244489650562153,6184917809104702029290157667501055600258714644745939446959692001433641321521519189568887875352292551357488091693058),
   (48,53682201872255944422758311250320704560609952774783078362823461414057429141481518059938015630593824239946597369732014640888489698310662230969724471915357451859580980965059043208022338341522401469640663702656888154287255737090964946312765025984974047962883972305,7261721996850238683337184727385461573556897969395481967335089646748675629918882200871392527886487613033913526583298),
   (48,58097563042457223362687937646162595218301541516319791273214201828823772270711594117947275428003053812087017265032198337368193853372642785313984301772563503449442215311846833876962409470845236662582923766278398461585763698625811292849817058395849252607245970673,7261712868473653807339550004516451097839622478110461737564641396698566510722772040842111800185773753347204310041088),
   (48,191339026751117732711141651571083915951209245505866530052009504396926950938217148386472716393911667913840155685263197132920596081936598248294078007533933685561562635687700072043055635280147996579182850027528352512250327716209786746099283926248203053467393,6953887033929243836498807866686511809536159674127001749009793648541500737744244062538813619396817919427715824682496),
   (47,11209271590252545498366335266465250768325727201037755024337758385667258176048013572921699176238659606748583454309015987402284158520164185378843445097331985523314007014826349507887340143695922226868669961263047673105579138879308340360673809,24751548660328443133699478497180830962679395152623969170016310840707187371276792019442335002535715712630660595714)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1293 : Link pp1293 img1298 img1293 :=
  link_of_trace tr1293 (by decide +kernel)

private def tr1298 : List (ℕ × ℕ × ℕ) := [(49,12639974635822140468091572507996710346219473130444986936300984591605134817230492566111492969861001445065839490358485174481643135394225451103343901978464867646796909431198797257783789475778026769541480947120566909954353282458546298251896313852149245883598702591111617,595982432252658688459106760286119049119186265819910225866422548267850282500231983506249016479053651624940639307434501),
   (49,11848816078429783413566586509402808957500213507968252265122517706788046790119984163684764836920169057621126581191615542427468875556263662318575472268665872340915117389281749664551090324350723086709509618201438610629595637535195846722412421135215097943656701511365937,1581791412866979313247032203450942043108622275972871082116797431329550167900793912002842871898368669973024097824342021),
   (49,13071960951063736454014237319854668126795636760279923984251089109649048746885267991273767188327052239118227503339820327854227664650628223657688588560576096692878467611365419689439256177920481532910241095561870705119819578986579003768604401675989260041591059554529985,1150069013284633020668691582869667931979994490084225002200610655004054148924476032205468603220775457322190276336616451),
   (49,12971591408269295416931944715356416659531145398610871432868684947132835069501017528792864865782545292159864692470960647691796041253070201028165298122389653679582947716616672517455108712513073768752758390294602082695166422562554182051098687188532820556948182952865841,1896557143360061119932396429532673185493719453691037305437455638551625912169519691729187808613771850069904880128362496),
   (49,45710155979076837253761301374429261990499028853792361013971513980201203519159579247174136290141705474118125770715719023918625364715808816662578802466168643046752693947097000746139069608447513570151731830733530874273020254595707286587715853913492139415257242977,1856847271652637231614409345394951437145311321735255130593289483184553516064965737896939263059840175237049011430032384)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1298 : Link pp1298 img1303 img1298 :=
  link_of_trace tr1298 (by decide +kernel)

private def tr1303 : List (ℕ × ℕ × ℕ) := [(49,13645898436391885262860261984186254054315330274812222634410831670578929281978523389653604459022996916981460401658791361544260229797165308410499495822833342010727619822731865232751816819379657317535776814619098958898509279480234677262079804677023290538844253478749953,1776813170184169949711454746637250589304335320144787340937321667547292561406447529843499467658534275228592139693786121),
   (49,14905692880608362116930912485260334531835743451281641826426007342990684359262839855995610465633767508894881633862669379732730847515429462585867481001834352399772980374358760994636490239360948196729520229531401734677603941105603169903375834551619087157129246343983953,1896711057694787979422798474566541847613573195488118804261341328171267548577412384811764738308150627619212887174021381),
   (49,13386114991647983121989544332240418567590895382399832144950751930578460622185045451460984117332103713091670068787980953922391838090452801497646618753509719668291585811333420101458686503072848611695287536698743083266310679991697548565098185783424697584938420801926017,1543936967089343200753515017958606301838045010121807932376405837019784512113730240249042467352500916672488503752721666),
   (49,12472687892815156623274416278565701857045316087404996750588890382556062290315739017890878187086814440189879247327111923795388543561604913792590789577424911069985225213607665444547554941255329059702907485845113383027569872535713822828104678145244016990506555302770641,1504531353513302919515759384975660570296648602600602339315580132398207651853427062052998612393809647438713553905650181),
   (49,11999371112400715275191681755470530056787032112052355346419127363265971151075278326347225382667326318761147862062431218817739409858348135461050653579894509033743497660985250461950690080604286090735411633355980084693917626043961856307846967159192508028617428218185941,1819139548660747916981214735667267436428239729689136795536548861210244580728979913725717165880560547974551320224400896)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1303 : Link pp1303 img1308 img1303 :=
  link_of_trace tr1303 (by decide +kernel)

private def tr1308 : List (ℕ × ℕ × ℕ) := [(49,17221604513572128112168340901051464429052286629399660326239230516710980270410932803617449845481982082574397240560041762184290287119123422976152088801254214937432466848888228861308596252836215495839444275393788936637170953690301065046802224178120963444670838719408961,1898243559250551838023013421594349514420532600822663205314907525365629033934268658937427459214864671165093902597357571),
   (49,14640748981854702925827175969927958177235773338537497644872908487615841840364202529776660375249905101584471307433321484210650559137248059009311015862193514376474651735449596191314652396617360191635167136002681020523323821944004096582463400651757745417660264089941537,1581333278069186814515619305838053720167406272066247498524104751779687335033149764308719256492443723877834118513820161),
   (49,15903504195537280025943235134386028973173595083893320456547124305586406945330148767077760763369926284093449635553027989331951697471363648340211319952605808102894115854386596613256925281418590930212671052786642282606492768826425784069023418703560675093704550767682593,1898558022029127593764140204027551159785350518976087331387720444149485980649367232860037038859753818905942706148739076),
   (49,15811498169139594933669013458045508396901193333974610060698015424747088302873798877465455205706874163717866166681612323667635928024740190275966483791094571217186036624099673965884785551639473780513232611125798269344329012275904165878032141453706115993708648445803745,1660915876959612110537090797408169797977609403371610846765619850798384642132150551888429217776897427635622629064312066),
   (49,17072530167416315463197613966582679442530268629423662071748167770377745816907008565397912680881764974092562402732324329553639831686939261978612272162055407007892500835501467101530421664457167887511235872666357120028341483032496164368972899177062925943111358491169921,1897327303434234295954791961062299624322785177376819653057051111731609857252704193452289966577474007091852298099623171)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1308 : Link pp1308 img1313 img1308 :=
  link_of_trace tr1308 (by decide +kernel)

private def tr1313 : List (ℕ × ℕ × ℕ) := [(51,3668184824302726391546561353289649383787283496970890181643702261439691577836907166820183030475429009339246077920021928441906278900930070208214897115722435863037537069727986684312725288969159101229582528169423538319620142560577559007430086010792562618837335188630329912657,127006227368317887574120261550865686213602669656921587424713661061942651793815489717581629293751945862504279054615257940737),
   (50,3923562463279075438078644352855328665625774430499812696643573300274358821478301659049713959662865945327457330052052354282584701686723226638794838984790251165681439234609555207030021801896415606310562864365650206980121556567622674302949596908697947799171100523048685828417,495566448174188478272108374120064421748729204904395479966672076247849448649648061161918335195896957687803053802063593985),
   (50,4181777859838984768711524629301565867286161626271288653390532336398866795796590464696819612437253489392652173373548119165334903602723113329729363253296983150250528501253569840611010063519713689767785116429630409263622091240958320623807995547030972089980511592123384228777,496157313517019574094516826100530015294235700159794009535350850367812151410645285777908877423901798357828016563336316160),
   (50,17075479123814000379028374984734394147501531830555153637386340892693271419068838547844336313040867164218822421097565970246643398666957820079961641082116025195485825950605531701820402971113742109107650031882952050300388781872040524674286195391978336371960646603141489,354940533541714380113038765213593152282586547848109755857541066388150992499609733207261590022397468166104240893760831747),
   (49,15958113665538245982918812392770810121567236552202170747878018842034127039391044119663984795642336050697963488034404859815301583096093760428107002393559626189626093793559596667570966837325996470834635614798376897701878768422404059436034827418065583028643495014595137,1502384343975655381823653102105031165934817881047278911341602468285980029852021830906323634925324635741046832640624131)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1313 : Link pp1313 img1318 img1313 :=
  link_of_trace tr1313 (by decide +kernel)

private def tr1318 : List (ℕ × ℕ × ℕ) := [(52,306133164816778321211947755884966205411301765463583837775941724819571059971869188330243572184326991872345458069818575328807734186176504804464171805221895635216865668757510464904363216704155210226128495234970045834787193084002057178139912789776196625584567156902219215733473874829025,33843463059069634901615152249694596395387149596103262707808188356956631420870391500611702774776330275015774496880080082567936),
   (52,303713562593361794210622294737025986936534619200683087747485664647655507303785263775546781009497497802093080359811497526100546003327047728816199039585854098096494212538865000980121057706169874033656816239821840778853024433764064690247902768084301345082772696486804199991441367533383,33822815067677146431236147568604959402713520779372297738432584053047111009044793943819337348201975308856542265167147675484416),
   (52,326616257078505878525620839871304995232282221896805394896266582838844342160897679642342884009504615802492288270107566587957134107798251923966674222690976216704638360514807338577521764828921001826175585599067960449175471919109678248540931690406938789945337932383404839928006101462017,33791737445773350651271646345103458256195867008232805616826020457006900038081789302334851988881865421543491766994309774772736),
   (52,349510224695866567243697503456310814288239402674516838183348988458701277116109750705719078734999583533287097082232289478334288554439884006009642482094496900677845894630495234855508231146237205399569219972044822418973975758979160969059768897285801441875471993379949091026261529365629,33835726436366019411822297909351175865350067107976137950166579057400244380129946305582381149838890041448707403536552822702336),
   (52,992614078360390474516283500262743008001282098181638344804888581958295209210137260463947059572101115660956311981000344467137577624344496156909216916783800071157360836120896637594372266431457377268357176681930770902537871417340902661244981739587479657352683640773359706485055393,29192840564688944837851437877909961670524137953996571802866693036912957480213564481483969103010136820407679461485043171919105)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1318 : Link pp1318 img1323 img1318 :=
  link_of_trace tr1318 (by decide +kernel)

private def tr1323 : List (ℕ × ℕ × ℕ) := [(52,267737205304972062581100672312981367534606769457582913965354612100699429183475510890234297268736658769089884597793675301107593168822665770746697928719110803644040491097638239267353128783463557896415584164423214408942738530773133744451655360171196754811353979089631461905035574936625,31160524624823993448122079499682835653489851634790735360842764554148019868627223543517070125814892685113150148045675753047041),
   (52,251153953721020605849914393838082607897886163487223236975793180925809335789138158540434706459545075192296607805630454750143761664545562838549087769234076192129871229702955344409271673282662769603630781837076175234386647349183033946559760511680436666380955740108612549536763869426185,31183764635775578801637311096912514106774632456119911495690467550289226364487191734232854566938496673041344035013351658684421),
   (52,261204980006545082422981404417581043014673310815384428907705658002494417689112045770861124005114266784899667222144927800548949029717461637364464847016053495530351472345514749876439636883752560953409413424491807448152934311864335735427913938943419547653651254184420049148034324653041,31862806834503757696133476874296182425427507432488632367584317322791356208386693728143912424760862955729745432239689515402496),
   (52,278727797835387691432033257760603426126338537062247860897556224361520435840758377551075635055196408830876432218116993853520167443691532886345891447683827390383920552828973106646644031638763458266982066676383392562259847554514377750269471840960593255149519502391938498493035751698521,17980711712243409801350246832833570190737855729244368508421955019763014515184178532908421228012819459734380657584804935305216),
   (52,288592602225373905018901369916796918326377972189930704892080105346309894478089399698176660225933831444939365727750785128137106975488084709553643286584193370590285181202344521230154197810022685562878394991251291749857338169546064698126393839911818699389958127893414852487232658630117,33184989339387303835189263038997007493676678017899012350135494000574697460693027255716619386243705317924465437816108798247936)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1323 : Link pp1323 img1328 img1323 :=
  link_of_trace tr1323 (by decide +kernel)

private def tr1328 : List (ℕ × ℕ × ℕ) := [(55,6045700263753452986241560667059185942296155704778198026225527192710264622944852617611490983084190190564396059243984803054587408891121601909376339836417625876850494087196550098498513135626325398681524195974940641722092128613527051435301838379092075099796431602205619937322544772815218404211066441993,600724884334270372864851601711628870350902182925461731620311869602413408255105558931972897950974912780628640175019496517163666572545),
   (55,83533999532542290965365015015330145198497756735290422125490532958675447059631977691599144473162471311867105027764790737702676385799877191111363340516789842216948539838053127241965001052601195690610907417662180184642689462431964035948043820985762641556746976088167366392871254842759480849,512431152087563078720216177500392387861919261767269456982235329516664986863307645609179088349370285382277009344125951634894243169026),
   (53,308871901178320723358564096951627603815887905712067830247455847604630666656138890410792934002074826766138969779650296438806202022860017626390744332138942217018523028868133069348780511392274885342128587442845324172984658995851470739294837469462739679242613869041731883092010596603537,8663926432323385707100263437428301370772752355367656397206814979690526628601579175501782190106285368342577729930150174076699908),
   (52,267045867788688555416082636924473294942565263361002841307115182477323929534506829457223650129561055389556889127245215409990896866725857747413911792118075453753030372643778107322817853356394915661081128999080292758286584640191796406104279538869632282731355368602152622610431904873985,32464511482546747670817691322403405023939218280184513801074369456198040265264937642167345173665024481300089479367469421497096)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1328 : Link pp1328 img1332 img1328 :=
  link_of_trace tr1328 (by decide +kernel)

private def tr1332 : List (ℕ × ℕ × ℕ) := [(56,6516083724114991646618460771533163915753540057605121653835636214282274825296509460039098338287561513196275570522078880848545542368353760122434573209916868542666442279815118528927921950433047937414906705213273325674092175397227997286533545426564912830891573759184530297232738371989038234477363748745,108491238266399949505720390792708929071994918743324359266985531551059234562939428951724233513835191221486637800384079389820704354600704),
   (55,5811946139298414804650024973753918855806882679136076245417764575852197845807067655852194158356382547362788835172813161575055795144524159430290629496038354787092288551652701367079666266898058696706915162199541197399772023914768446231672596381725371127034915652919956468330430687382152989145372586785,545661904771921715230728529511547449382267227395963352522850261620740926807925893095532875210355591321089335439279421186376938489090),
   (55,5863041109370961922595122572228232823734855907621935068207822450113552687659136822414241451002763642623950293361949332482144075026517242693332247129231662168737687709845029721330189414943369125670596302920650999967010226012761568078411924118291540658389218081406219762176520336652579563919326338185,601201436269084149245327426311620682106222382701831352679983045515169786308667064782029952160316833529590693740613623656047228289025),
   (55,6006741207227885212798334332460148255197963530916388977082076475107072323630677839175350835575930630461030804013341588603747245033434366585592442705358165718296080967425084120837379630765083616079479507612171471474156909117742745259464939041986527773880743042077512615648023779554805490094965028385,601158450448811534859688031670371795179804538266012950592354521529881621397946933307342970061017059190138588743354955569050381713920)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1332 : Link pp1332 img1336 img1332 :=
  link_of_trace tr1332 (by decide +kernel)

private def tr1336 : List (ℕ × ℕ × ℕ) := [(58,131143555247885198433998790352219282755788524836459568719752760806638513828647495016238773976764903627651075603679778369540781561073247441841423943324910519687210938795760848935804907611813932795022159362608069660317766600204072354665880317554370543718498920725339587312727486522686327465434140606013375516943081377,10646890380393133848588365433890056920732163700888970213369729223411658718546449476402625789972192253120162844007059245351502705838776320513),
   (58,108164732176456918761422205440472609035262432110388851551995757138285996062755683896643573404934978131805462524562908962948633311129363475519575254709362212632350812058710536086041487513244205777727110683570664833574206627864361512374140984138064382516008758821173661716363087977919580041508144237453847575556023521,10458644840362442777688852762832630363795863272258632768055288351172765584576128328844395353160037410141262171941136928227418734518684352513),
   (58,441450840299547870034100991708229334358901852732868887348625541507346365588829092428965339580371663051794060553664049461527361873312837459040218681691268609804456482426868255973454127401539942768895433000459519763217204261773892013472558846339622798892848502408522207119193771363060479069361407752411680109777,10460089966811051394804597473112983949879775260611494616467170843394309419215857153656715252061385534991856035648227471550035276460630476544),
   (57,1784120706401704336662196655454678787705316982920592536249492057025535440134639899538069436097592938408510819643505226191664896370933565517616829627175381421006151248269237587493184331780168756596599993060992273726893294397434969312848699242489706764653869083846961926756294555622669637623973528010522177,40127209323997780222747628113046117825233207576898767403710346167643000340070441347266913117567082641249008032273035949305778424351097856)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1336 : Link pp1336 img1340 img1336 :=
  link_of_trace tr1336 (by decide +kernel)

private def tr1340 : List (ℕ × ℕ × ℕ) := [(59,128626846248936876160358844684218058711715276769459911190621561724294661391964281677466697289086388467699525777658651872941092352190230431022740392378984393701383804549734662258036336456367998539924127603073936413914870915431347320640109185458300837615622334658409054239866448407772526674111108144937279508322750033,2678155908264566947765139505094694486222846171517088813029781073729447873778139961074174785457738824636012513600261932535848561922325074083841),
   (58,129325771136751411326488057796209230545014393578616250674666937922442416272643839863642726196860799591755249496426751802598302971763980244728610525799517115619812524831760456325459100591506742632474786907025902561672488576794381311011314234744673455553257369419545833056049378653421814803994982050507843698017205185,8042630092204205535397722518266255946761327798208958395613477832620122805752800315953895554641838501289694380348087189781105735553186857733),
   (58,124538143209797392947291820617474528649939079327745687329149534609750678287716226593169155643256735608974365034578139851769176670426038285317520488063695638875324788978009533368731254282985336799951386853417202744493691575648681380601166847136167086958423614286357748992810267351501839122006601744142751903697365249,10275478620358520021779051720154637461900166735889146572813851421874085045762726916152420321333990051037552980698352760991153214979022389508),
   (58,124930748116335018036221642372980773279914082481986909713626178947011780289156619380796468971281491618047029987536999515822326660246220621921625434072082540134010532386986078255297587938955089686513249397945513524972821567501892287717996930118931653965548359098916145153880680182077769741700807701088922745321057009,10644712725615181627235598088321296397571763104555734074165531904968182874466032175620639885860227869440082248694495437621006468103530611458)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1340 : Link pp1340 img1344 img1340 :=
  link_of_trace tr1340 (by decide +kernel)

private def tr1344 : List (ℕ × ℕ × ℕ) := [(62,638949336385709775652233331952177369274565397084870872820465985055682244597092463904492164748696797234184016056191658173104496705162193674904857323525590482870239474267216053746390793206668563353348033590648611404148910781099464015652365776282128986426356649293279624300435782817924777963953392762240387961006188218605053228010180998401,48924777760684832788734839197500580929293155701604951253863042669260509679120877587359114417333505801282355312303488174549782555220664539247326266116),
   (62,2574810628352096030450971222095619681316211463885344062723755503339982637276550716288040975022025521338435817029136086485080048911986660916735999553477267772763637111812972319938342201411922625174405768792618508677364245312578209354209907227888824099219849020705336593049541983279481087009146703306975859710763826858032971604331261,48131841339846853308222446495856042145350858511591275630497621431568222461449293244944542870535820599428492457009971751826520629105857977257168142849),
   (61,8327727524757284351359346978698044541447656192354353145702258485747662667776297757704573441728654069953567205565037982434759414130129254673841525938696976589566017129223229877230891175380503484834566153314184734844152108895585339139290760533357434792418941197243495185168991541399379526032740653877851241314808314142021416681,181747119471873938471815118491927863531110288176529701237744020235203384909189565117904936292322960038531854110037790047557785529505895891559907335),
   (60,33101223422027905655357158434555796233203330301803396214204216085554663484612929729746049805207037006110831548263845659309135288492347795397883601205969302682457310935495757504070562914295123736160357005078835671128510896636867612090215218097963474626108649045388545303434873846507966637228208778880824313373833493246081,600295602490019408073414074681936425491834919084409991771371163549423502887631263305849155998347134061483202566150172549731164029462429592715776)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1344 : Link pp1344 img1348 img1344 :=
  link_of_trace tr1344 (by decide +kernel)

private def tr1348 : List (ℕ × ℕ × ℕ) := [(63,544003819709946658770962833574378011897316486393425248900260107309389983567036503010038017154439945617916292219155628494436919670186183328639980400619819479038034208901611047409575839279501231038850915691967655960117948356194817057472216974628345974340048639396760816854317827327991864442946285428530382612914165649784185472864770873857,12119555741785416459193877346779764506750621280925925519530248626897103380477341593021346655767433439131831617634452254302159800395090139520998762873091),
   (62,543107474368990753691812443458866293151698619897756348673086765142190994177033698916854110316465702722752186765739347370024969947996428760146939001763523004365172130301009350364364097500876078696566902596598280877852400447438967313115442589116932093860739624493836932508166513194716245754381218997748687721725500007101457771052516279183,48934142816728968738194682545312065665194075622934683098416017097316574924007897947631442234794051759588804335669578394737716459102952837104965780736),
   (62,576195764235460037283701073922896286947683903355278922381086291504708815379735568978545974960632914442261970623169123626980976009313894611697310736060318090314211038046443042788294981334474559331747131491282614813804342148404839123122535702241357862258335087468383428521988081104622727676023874276722671514019104606810741580481808341561,48937252272890439683344877142862738427896207441821808197537649841009981042310519920844932285962321044843676856412667228627910400160382688587232053761),
   (62,612279083264436748859555574541868821924787937740561235472370886672497689234025923243344504824471209782043406797095463582830434072280088282478732226849134963520090806435839843883421422910432958134804360181842279777541752395409739563263691931152364286104522812606629578956466611068281138926718558496292320678936498218098393233960504437181,48934142957942131841768271715393331695840407948502952164765909210619044203141877126569265244972836646319829905721494353484317996208546927838260299011)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1348 : Link pp1348 img1352 img1348 :=
  link_of_trace tr1348 (by decide +kernel)

private def tr1352 : List (ℕ × ℕ × ℕ) := [(63,122508932277310681499183347601679643143414502270737048555301023018903996544016384748647354077200765755569690147269695692256808147432426063620344930727823651990521362179367559550356989325979590148403478989953479193495092068661642307269706050425651729077164740885551790597498014703701198757760633489065091494264729145470927803422019801900157393,8842984108700425204305217812613162431712654343620602773303955657883150504206754212043112226218377597709135725054296483559367307273644014064901670241793),
   (63,131262939923095735891029321151248749766847261492163852695229238556972366278172108276732881742049350403470590606577245652706528139480479473065821732493415442163548806142513387571428439669555127622029147923971762859394312747482635128724830036761547873705619558946113127785765959840014837663123049157331858328305496956055857748824063043405382561,12733285286955114425366134761426189347627105055644924967073925961704607690213324827709078185339729993028404628802228253235896023428858048447169197377538),
   (63,134045645941226836747255632305992421151287966367526490754059178580135945734494742083298284896881453425439879549289459896748203038281373780047520656227832332789989408916310673746172071014021034161208601475451602033887578431225252832158325263694153732356606624853958205637717357027692574206843456389527439722022276386893669384740046878680585345,12529538112746581943941478091401979762097628750104050185430938614430399898938026637367141337183174275192265689014853608342600598660903074670442975527168),
   (63,139402737742117569993484395320593969220351014737071794261039996101474075196253342174679381671876324824429676498788735589888157360453420661966348251099201897778977586286026855013763555636573043588754451483889621544527887578167853194812087052516129319754218899273931957167815394483763399069371834395651804417541081401322502616186136774226254753,12324954321406546357805905086702827490039962106627782722344638022753418871772872455594434690188763789082215625022513317821875457924299683241951515770888)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1352 : Link pp1352 img1356 img1352 :=
  link_of_trace tr1352 (by decide +kernel)

private def tr1356 : List (ℕ × ℕ × ℕ) := [(63,123067923003766284275902304492587908664466062498534411990014485562661826623761628621248246795818930219173871815899871775249896773273332141390517246327175275433431788802110964097588700016578456646715951708784312837471942828136186600877916765421911970895069802189517849198324299247526469388780913549675357474084657854647576299470120606000521257,12717345615183457481327333736878629814847771234204781158295790023014399719567992002572829712940534085464592737697065776949246526348895116123783305626113),
   (63,132601723247333938242704607627791354253743460242286439541906720096867898645610220538853843229463118293515443056687684305678500104477283184341916477352294662206012050841415528214565401332018523767949737225961506175319595059857672300445307973659768024924144720526210003207674569309023986110961068414883213096992145062803147717473377935987866201,12730931489215082657971633103889758666782553382143865753824067907239623699298240131360122808610566278636980171585498361780764716059078201331393918731008),
   (63,113712210448580665849211134069088263185518348191927608334273352206853470467510141563675169995721949446115202842364474251982688758129836240324186397606819520928317601464741037788102037699877387785175846206310204738112979846494492196899066133284351059514945531210060843224063686128054565900678234210560715491528484185717619070899711951507853889,11298766930223344242637170480622264225497409018765215568812570583529125157144760581268136791202651594555568550630957815465098899473736888234936848287488),
   (63,115738257995176102123508920876288205963149338563560732099897955454388863956273944813035322065521462339004081286268493517399600827356483547763017594326923529597391743699264271145933076657872526326740517429734565058971912622018875895131854288768408861829852681276381591064139450256174823043620582157640435831167031543582665466009617207769987553,12712550633746547571249747501082457153992656535408821880891450040998798443047713516384649046574428084667366430443143976181963707504997358458628603248643)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1356 : Link pp1356 img1360 img1356 :=
  link_of_trace tr1356 (by decide +kernel)

private def tr1360 : List (ℕ × ℕ × ℕ) := [(65,11535848370251022563244082541785826819935895345371623514911522102760237562881059042132336576338411422553835985004354831560837018230569319725901263419407321310358153889604976742041137639066031502407339837997124168582980731599613559594135962600751413073445191914101640695009125243710286835186638270608688767011944472385575193277311224601086999362437155169,861404654220293755757124929842808123092294809074909609561926809117070050725526866200426421236397687326339658278050024843105000917079167083659582060918145540),
   (65,7145016152618968469285958626675702131239235831716031595163554856606181535621818528365921251433044577073679493105815077773636235506815367925074452578603297709680945323114633842567326226604834989828018719028090104841799338836848706740872637362415546123312825421314023429212840394090406177312429652305732436792053865465947072644916734210270629888904174113,834647340816668525390657094175520352392539693588415266776577681240441281984604880113152834718086402021369958603809900088329044129237497828885056856034247685),
   (65,113523488817736805896385170137006175674867999091864892015612148047422376306121170253051861360710932983862570386878591002130424873069081153469918092586343471274940566416345906865134246909134504598380261127435433226438422555552358930083156846568063344504724104131873530573785106276528595428259701630536799463715139466105262033710073971648792801,834229577562114231126177487912561778107053626438203184642099616058610084084035334873934266899926545325451078463802185285173919543638587059236414279645792258)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1360 : Link pp1360 img1363 img1360 :=
  link_of_trace tr1360 (by decide +kernel)

private def tr1363 : List (ℕ × ℕ × ℕ) := [(68,660832657612068208516531056589020324935051952342603624846509498171952033093326307175917126979347388162053813178306293356758423230130153319006515177735512702165708542022743461821196594596244923668403138757684126313108429486108201465807513331546305045452993788773892503529639210648284783974697610396520930649332585352234082308266029703703413332410589692371145098301,14004816069683636317886289601828563207453612186311912708968216662310882173490346766326995689867049636259999392567014103769410201748009031475111422185695206749896705),
   (67,706106746864866985542991866241809973990513230636955188628826734538772015178881610990781996588008684592107745072758125539338193892008009087764261224750621365767193327771951650149428905234544806045807006147020339713804848023029292024033006969147316439836383325020353542816351543017578181518581144813312440654151702800055235765164974787786827785754135099578756408969,58200455070477607070334323237275658301183482625356569926209989802083590951103882555781252202561539738528524107979581961939624136074973249228949229427026943018241),
   (67,10878977873443671904451206851183263431042954570539731446120794312151637288680987373378434985963669194053660093916018645950143610583015711884994225142747591008281685557054506247208527584577410064416464171689880511639939201686646272071367165269489582292587306084028176570747745997236902547579869627062440267474494108740758745395561066189486663795227258673,56450011548512838897572646427566744844289930270465945653461158381801081463660322401198614736985885097828484498817856348872345716159157643093192773265831154155776)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1363 : Link pp1363 img1366 img1363 :=
  link_of_trace tr1363 (by decide +kernel)

private def tr1366 : List (ℕ × ℕ × ℕ) := [(71,2998132080102483511429004381601817315899479531755602074473893067463844597516991175964244639558383342646514858986257452828885912562301665867877811480983583213991906431712925075115379254676212064005045978059100961791220131530095861082445674134749601334936488358148098786984776540211131174995432098597032396431215903286515938085033183510150568782181907939779236611270360846504391474451321,265198501531465416820073142115224165090479710439374297949658966318940274621186935682135740139493542635913106830462567705884851224399393169698358410906768000340475660011265),
   (71,175558544995948157620475904938728447451076800802048665579547229981644629617859022949751698812749482522497542452169888966750514527619782676471793702773929921274984977386931221424027218421069277769742825900192570390217941861477379228488490750490146162199444846366626917197238333242199016375458534629916827102621506121972858789428193970861910884361302216814487659717360721,238750241902024523727093655066070399923772442801151833966777906406275249983834319845824081863422861405877518816075908592096952834984512485151168128541502967351067942783239),
   (68,187446779553995345882443324164314936396979993434974661568986765577397660082257678382885721337641115372349124196698730412820308199266394439790152424195018259845988612656098250976715844779718952697183260361552462967298498225087668177084385800258494742556007800423791376105594077530652843961562079181488004867074352922164811147055662441252971255048845848134159617489143633,15129578988954606031804930706650653964996974871059230991227051204560738214514782727976883933799451739116404210185529271093956990996192383939530713720271145026846978)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1366 : Link pp1366 img1369 img1366 :=
  link_of_trace tr1366 (by decide +kernel)

private def tr1369 : List (ℕ × ℕ × ℕ) := [(73,200766937616869501865394669038927993905298613267190822408076738614245810606187349430405804809690719352451887174823777307501577075888716423784791220568132417573987118861245659572960089770963543750091134556131519036322277754473693073375184493088810333813676730690632157529224350197928847472650159165771635612584916107658021359359846647518871644357264805278495023298055247219788964664905787406323281,17872709496311121136747912504031349849751329884401552922370671519135916478169910184143804408860992307755949050907386093513833695897277226694114266754561275724275621231957051398),
   (73,2594230886809517548833514143809518384226351877142969005879889747331318277328571586951392229563401733040637222536703853656257550750506509947431782476676988478493522664370377883759860901339528421225253078311300685840824966856286793799611096703500929832545542033621788009077793473537104550733153986174896231684123057290008630142571283856625255201933775538573655874432207480362902136062881,15402243633033541419384909697189668112339686153240935090280312971074693015174333954958608933272160684822787086392699903730998820651897534560946137332207582519847426052598926600),
   (71,2783138975616041602646464448062724218426634134408619312082868313230095098895521789549084595282430921838583129616813384089781643036862081892677690139990097873463869127687983596940559371269625082937192596375933281538726197902149182973474857580695903768387926678180067345974481952725486556991567139343045661815497738811068091737830713654770661270629002551269455461819317977339247714402945,261439281144736617160447322353993538223425696673816348031839616342601515091223219786848721654457380039111572319936098511146272785889755527534530343926746396216021920384005)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1369 : Link pp1369 img1372 img1369 :=
  link_of_trace tr1369 (by decide +kernel)

private def tr1372 : List (ℕ × ℕ × ℕ) := [(76,3980111093096314778320972520848590861969546271826403913557120518108579872755626995255517917494901637309794248107194228125774806203157206731563147771370301311082954379949998302642211407145942915779538243335590185205536856126628253492971535587382221910867142917161264568761030614198933629596947873962398908532770348311421316715270769001652408508226021486053131234648139257725949310666740549273808665085273912416081,312271956927662833718726368499990907492994521591499877611719935373144412011246929101248363313435727370420373843829600906409915350551039897910793058713873529695112909629655951870002945),
   (76,230217068455277970943473960027388617292613062906220319640786890531362882740738826294759017242711613308299863995886066365053088945174662330307011072680860782470944859927152528948304530035719327372319238226948315486927753179127027208464908409322381621643804048392596019934030588918109401271441186931168270166058634308260584868827246617267453886909606343905159057012516737925901828276926232593210753,299823221507904587050791061903781878701593664472758292438907653690916408128650297262169201497854983748459615365684821673009358462577582922734259760109038387031412664361697217111197444),
   (73,196019603891387525626502242843136863142810893028250281032915568193437866782605728059427101462633538153736213538584538328181653310614680660111589693744736185254518757111853784477831776950969757216192410548493620474517999237676719448035020127440055831927241283293488957340788391161621895807327253020784461265642357198936401907468224489036156413622378381929208345114301788851812313620782560313639265,17843804408468445755939308236310429822624985677872449363529013613799262301815420562174966716474398133089038665561123356085204024993352316104128641857046116734351742155309976583)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1372 : Link pp1372 img1375 img1372 :=
  link_of_trace tr1372 (by decide +kernel)

private def tr1375 : List (ℕ × ℕ × ℕ) := [(79,72049957476645074885124642762346253882595029702342500518793558718753628771955577547712968777017373614533988818266755237455698300102153586429970547360329544827417204059573643280782967980753941396873497069760746210358923556507972083948835788528286522800847493426903226782931264938414271815308988932486836541375699610109274083078779131278872093082471495279725178388395444126605039445264734128691385253529739363107029659164495608193,5451170453063965515203722900263142493975311721470940465812544732222762683004531201509281256608596077218701271842751609595476207129093173665019593986213350435682512681072113869512180958298881),
   (79,265222671188872056830471169030534927603773123360774834635796285550926270023392279837767686075738714057333387754417760730050586854707170208706169855291273169563545704311649230465879539520958051847424327969131522607117859661827817489800258033548381793370761446090004849648779053482580885127852481955501139572293538395614676734155186876734719343449285108012941191103481507429438204327805869604201825539299329906804791678635121,5033466538513690989608987731154088705986077025562752326745906825140439336936089510431973666906449163523276688245327530733800752409963237454165841313757220065433447592365242832424034306819584),
   (78,3713078317599730495516204611239815063875151847440016517218534508587391797087524830167234763444742915385671734480085406403483276436977109628829775318650176837817617937999703831506211933411593443906061619406582419441490732216082409850062745861402263055816273703141019773375417407958172028148209360807877162476221103081161255624135044896043515407586170655843619085140138405552385554950305209652337741905443334422017,18572079064605832234872629497772482719657475067480595192142641598751259391960395592581791840733641355260401898217683340729544192824826139421683076114973046677584811802107836643953133093120)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1375 : Link pp1375 img1378 img1375 :=
  link_of_trace tr1375 (by decide +kernel)

private theorem runqsJ73 : Link qsJ73 img1206 img1182 :=
  append_link link1182 link1194
private theorem runqsJ74 : Link qsJ74 img1225 img1206 :=
  append_link link1206 link1216
private theorem runqsJ75 : Link qsJ75 img1241 img1225 :=
  append_link link1225 link1233
private theorem runqsJ76 : Link qsJ76 img1256 img1241 :=
  append_link link1241 link1249
private theorem runqsJ77 : Link qsJ77 img1270 img1256 :=
  append_link link1256 link1263
private theorem runqsJ78 : Link qsJ78 img1282 img1270 :=
  append_link link1270 link1276
private theorem runqsJ79 : Link qsJ79 img1293 img1282 :=
  append_link link1282 link1288
private theorem runqsJ80 : Link qsJ80 img1303 img1293 :=
  append_link link1293 link1298
private theorem runqsJ81 : Link qsJ81 img1313 img1303 :=
  append_link link1303 link1308
private theorem runqsJ82 : Link qsJ82 img1323 img1313 :=
  append_link link1313 link1318
private theorem runqsJ83 : Link qsJ83 img1332 img1323 :=
  append_link link1323 link1328
private theorem runqsJ84 : Link qsJ84 img1340 img1332 :=
  append_link link1332 link1336
private theorem runqsJ85 : Link qsJ85 img1348 img1340 :=
  append_link link1340 link1344
private theorem runqsJ86 : Link qsJ86 img1356 img1348 :=
  append_link link1348 link1352
private theorem runqsJ87 : Link qsJ87 img1363 img1356 :=
  append_link link1356 link1360
private theorem runqsJ88 : Link qsJ88 img1369 img1363 :=
  append_link link1363 link1366
private theorem runqsJ89 : Link qsJ89 img1375 img1369 :=
  append_link link1369 link1372
private theorem runqsJ90 : Link qsJ90 img1225 img1182 :=
  append_link runqsJ73 runqsJ74
private theorem runqsJ91 : Link qsJ91 img1256 img1225 :=
  append_link runqsJ75 runqsJ76
private theorem runqsJ92 : Link qsJ92 img1282 img1256 :=
  append_link runqsJ77 runqsJ78
private theorem runqsJ93 : Link qsJ93 img1303 img1282 :=
  append_link runqsJ79 runqsJ80
private theorem runqsJ94 : Link qsJ94 img1323 img1303 :=
  append_link runqsJ81 runqsJ82
private theorem runqsJ95 : Link qsJ95 img1340 img1323 :=
  append_link runqsJ83 runqsJ84
private theorem runqsJ96 : Link qsJ96 img1356 img1340 :=
  append_link runqsJ85 runqsJ86
private theorem runqsJ97 : Link qsJ97 img1369 img1356 :=
  append_link runqsJ87 runqsJ88
private theorem runqsJ98 : Link qsJ98 img1378 img1369 :=
  append_link runqsJ89 link1375
private theorem runqsJ99 : Link qsJ99 img1256 img1182 :=
  append_link runqsJ90 runqsJ91
private theorem runqsJ100 : Link qsJ100 img1303 img1256 :=
  append_link runqsJ92 runqsJ93
private theorem runqsJ101 : Link qsJ101 img1340 img1303 :=
  append_link runqsJ94 runqsJ95
private theorem runqsJ102 : Link qsJ102 img1369 img1340 :=
  append_link runqsJ96 runqsJ97
private theorem runqsJ103 : Link qsJ103 img1303 img1182 :=
  append_link runqsJ99 runqsJ100
private theorem runqsJ104 : Link qsJ104 img1369 img1303 :=
  append_link runqsJ101 runqsJ102
private theorem runqsJ105 : Link qsJ105 img1369 img1182 :=
  append_link runqsJ103 runqsJ104
private theorem runqsJ106 : Link qsJ106 img1378 img1182 :=
  append_link runqsJ105 runqsJ98

end FoldJ1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H4_R1.H3 := FoldJ1.runqsJ106
