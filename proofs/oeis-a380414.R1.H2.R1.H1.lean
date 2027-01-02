import OMAReductions.R_oeis_a380414_R1_H2_R1

-- Credit: @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bae48819b0b80db0c6f29c16c4718336f28740ab/proofs/oeis-a380414.R2.H2.lean (via LTS Wiki)
-- The prime-power enumeration and totient checker are from R2.H2.
-- For this endpoint there is a single trajectory, starting with zero at depth 1110.
namespace OMA.P_oeis_a380414_H2

open OMA.S_oeis_a380414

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

private def medPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

private def P_med : ℕ := 1148009779463724869752641044503439352914643609433120834202050599793852897965173413063138929705065910036206798477654985486094399976266134780423038459031248913692142143770333531223

private theorem P_med_eq : P_med = medPrimes.prod := by decide +kernel

private theorem medPrimes_check :
    medPrimes.all (fun p => 11 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem medPrimes_prime : ∀ p ∈ medPrimes, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp medPrimes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p (by omega) h.1.2 h.2

private theorem medPrimes_complete_check :
    allBin (fun p => !(11 ≤ p && noDivFrom p 23 2) || medPrimes.contains p) 9 0 443 = true := by
  decide +kernel

private theorem prime_11_443_mem (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 443) :
    p ∈ medPrimes := by
  have h := allBin_true _ 9 0 443 (by omega) medPrimes_complete_check p (by omega) (by omega)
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
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 443 → q ∈ l)
    (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 196249)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x)
    (hmed : ∀ q ∈ l, ¬ (q ∣ x)) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm443 : x.minFac < 443 := by nlinarith
  by_cases h11 : 11 ≤ x.minFac
  · exact hmed x.minFac (hl_compl _ hmp h11 hm443) hmdvd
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
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 443 → q ∈ l)
    (hP1 : ∀ q ∈ l, q ∣ P) (hP2 : ∀ q, q.Prime → q ∣ P → q ∈ l)
    (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_lt : t4 < 2 ^ fuel) (ht4_hi : t4 < 196000)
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

private theorem fastAfter7_eq (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_hi : t4 < 196000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7 t4 r4 = r4 * t4.totient :=
  fastAfter7Aux_eq 18 36 P_med medPrimes rfl medPrimes_prime medPrimes_sorted prime_11_443_mem
    dvd_P_med_of_mem prime_dvd_P_med_mem t4 r4 ht4_ne0 (by omega) ht4_hi hno2 hno3 hno5 hno7

private theorem fast7_eq (t3 r3 : ℕ) (ht3_ne0 : t3 ≠ 0) (ht3_hi : t3 < 196000)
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

private theorem fast5_eq (t2 r2 : ℕ) (ht2_ne0 : t2 ≠ 0) (ht2_hi : t2 < 196000)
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

private theorem fast3_eq (t1 r1 : ℕ) (ht1_ne0 : t1 ≠ 0) (ht1_hi : t1 < 196000)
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

private theorem fastTotient_eq (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 196000) :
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

-- Sorted deduplicating merge-sort with fused mapTotWrap

private def mergeDedupAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _, [], b => b
  | _, a, [] => a
  | fuel + 1, x :: xs, y :: ys =>
    match Nat.ble y x with
    | false => x :: mergeDedupAux fuel xs (y :: ys)
    | true =>
      match Nat.beq x y with
      | true => x :: mergeDedupAux fuel xs ys
      | false => y :: mergeDedupAux fuel (x :: xs) ys

private theorem mem_mergeDedupAux (fuel : ℕ) (a b : List ℕ) (z : ℕ)
    (h : z ∈ a ∨ z ∈ b) : z ∈ mergeDedupAux fuel a b := by
  induction fuel generalizing a b with
  | zero =>
    simp only [mergeDedupAux, List.mem_append]
    exact h
  | succ fuel ih =>
    cases a with
    | nil =>
      simp only [mergeDedupAux]
      rcases h with h1 | h2
      · simp at h1
      · exact h2
    | cons x xs =>
      cases b with
      | nil =>
        simp only [mergeDedupAux]
        rcases h with h1 | h2
        · exact h1
        · simp at h2
      | cons y ys =>
        simp only [mergeDedupAux]
        cases hle : Nat.ble y x with
        | false =>
          rcases h with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hxs
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih xs (y :: ys) (Or.inl hxs))
          · exact List.mem_cons_of_mem _ (ih xs (y :: ys) (Or.inr h2))
        | true =>
          cases heq : Nat.beq x y with
          | true =>
            have hxy : x = y := beq_true heq
            rcases h with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | hxs
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih xs ys (Or.inl hxs))
            · rcases List.mem_cons.mp h2 with rfl | hys
              · rw [← hxy]; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih xs ys (Or.inr hys))
          | false =>
            rcases h with h1 | h2
            · exact List.mem_cons_of_mem _ (ih (x :: xs) ys (Or.inl h1))
            · rcases List.mem_cons.mp h2 with rfl | hys
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih (x :: xs) ys (Or.inr hys))

private def sortDedupStep : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: tl => mergeDedupAux 256 a b :: sortDedupStep tl

private theorem mem_sortDedupStep (ls : List (List ℕ)) (z : ℕ)
    (h : ∃ s ∈ ls, z ∈ s) : ∃ s ∈ sortDedupStep ls, z ∈ s := by
  match ls with
  | [] => rcases h with ⟨s, hs, _⟩; simp at hs
  | [a] => exact h
  | a :: b :: tl =>
    rcases h with ⟨s, hs, hzs⟩
    simp only [List.mem_cons] at hs
    rcases hs with rfl | rfl | htl
    · exact ⟨mergeDedupAux 256 s b, List.mem_cons_self .., mem_mergeDedupAux 256 s b z (Or.inl hzs)⟩
    · exact ⟨mergeDedupAux 256 a s, List.mem_cons_self .., mem_mergeDedupAux 256 a s z (Or.inr hzs)⟩
    · rcases mem_sortDedupStep tl z ⟨s, htl, hzs⟩ with ⟨s', hs', hzs'⟩
      exact ⟨s', List.mem_cons_of_mem _ hs', hzs'⟩

private def sortDedupLoop : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [a] => a
  | 0, a :: tl => a ++ tl.flatten
  | fuel + 1, ls => sortDedupLoop fuel (sortDedupStep ls)

private theorem mem_sortDedupLoop (fuel : ℕ) (ls : List (List ℕ)) (z : ℕ)
    (h : ∃ s ∈ ls, z ∈ s) : z ∈ sortDedupLoop fuel ls := by
  induction fuel generalizing ls with
  | zero =>
    cases ls with
    | nil => rcases h with ⟨s, hs, _⟩; simp at hs
    | cons a tl =>
      cases tl with
      | nil =>
        rcases h with ⟨s, hs, hzs⟩
        simp only [List.mem_singleton] at hs
        subst hs; exact hzs
      | cons b tl2 =>
        simp only [sortDedupLoop, List.mem_append, List.mem_flatten]
        rcases h with ⟨s, hs, hzs⟩
        rcases List.mem_cons.mp hs with rfl | htl
        · exact Or.inl hzs
        · exact Or.inr ⟨s, htl, hzs⟩
  | succ fuel ih =>
    cases ls with
    | nil => rcases h with ⟨s, hs, _⟩; simp at hs
    | cons a tl =>
      cases tl with
      | nil =>
        rcases h with ⟨s, hs, hzs⟩
        simp only [List.mem_singleton] at hs
        subst hs; exact hzs
      | cons b tl2 =>
        simp only [sortDedupLoop]
        exact ih (sortDedupStep (a :: b :: tl2)) (mem_sortDedupStep (a :: b :: tl2) z h)

private def allBounds (qk : ℕ) : List ℕ → Bool
  | [] => true
  | t :: tl =>
    let s := Nat.add qk t
    match Nat.ble 2 s with
    | false => false
    | true =>
      match Nat.ble s 195999 with
      | false => false
      | true => allBounds qk tl

private theorem allBounds_spec (qk : ℕ) (l : List ℕ) (h : allBounds qk l = true) :
    ∀ t ∈ l, 2 ≤ qk + t ∧ qk + t < 196000 := by
  induction l with
  | nil => intro t ht; simp at ht
  | cons a tl ih =>
    simp only [allBounds] at h
    cases h1 : Nat.ble 2 (Nat.add qk a) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble (Nat.add qk a) 195999 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | htl
        · exact ⟨ble_true h1, by have hle2 : qk + t ≤ 195999 := ble_true h2; omega⟩
        · exact ih h t htl

private def mapTotWrap (qk : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | t :: tl => [fastTotient (Nat.add qk t)] :: mapTotWrap qk tl

private theorem mem_mapTotWrap (qk : ℕ) (l : List ℕ) (t : ℕ) (ht : t ∈ l) :
    ∃ s ∈ mapTotWrap qk l, fastTotient (qk + t) ∈ s := by
  induction l with
  | nil => simp at ht
  | cons a tl ih =>
    rcases List.mem_cons.mp ht with rfl | htl
    · exact ⟨[fastTotient (qk + t)], List.mem_cons_self .., List.mem_singleton.mpr rfl⟩
    · rcases ih htl with ⟨s, hs, hmem⟩
      exact ⟨s, List.mem_cons_of_mem _ hs, hmem⟩

private def checkStep (qk : ℕ) (addZero : Bool) (src : List ℕ) : Option (List ℕ) :=
  let s0 := match addZero with | true => 0 :: src | false => src
  match allBounds qk s0 with
  | true => some (sortDedupLoop 8 (mapTotWrap qk s0))
  | false => none

private theorem checkStep_spec (qk : ℕ) (addZero : Bool) (src dst : List ℕ)
    (h : checkStep qk addZero src = some dst) :
    ∀ t, (if addZero then t = 0 ∨ t ∈ src else t ∈ src) → (qk + t).totient ∈ dst := by
  simp only [checkStep] at h
  set s0 := match addZero with | true => 0 :: src | false => src
  cases hall : allBounds qk s0 with
  | false => rw [hall] at h; cases h
  | true =>
    rw [hall] at h
    injection h with hdst
    subst hdst
    intro t ht
    have ht0 : t ∈ s0 := by
      cases addZero <;> simpa [s0] using ht
    have hbounds := allBounds_spec qk s0 hall t ht0
    rw [← fastTotient_eq (qk + t) hbounds.1 hbounds.2]
    exact mem_sortDedupLoop 8 _ _ (mem_mapTotWrap qk s0 t ht0)

private def runLevels (addZero : Bool) : List ℕ → List ℕ → Option (List ℕ)
  | [], s => some s
  | qk :: tl, s =>
    match checkStep qk addZero s with
    | none => none
    | some s' => runLevels addZero tl s'

private def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: xs, b :: ys =>
    match Nat.beq a b with
    | true => eqList xs ys
    | false => false
  | _, _ => false

private theorem eqList_eq (a b : List ℕ) (h : eqList a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [eqList] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [eqList] at h
    | cons y ys =>
      simp only [eqList] at h
      cases hxy : Nat.beq x y with
      | false => rw [hxy] at h; cases h
      | true =>
        rw [hxy] at h
        rw [beq_true hxy, ih ys h]

private def checkChunk (addZero : Bool) (qsRev src dst : List ℕ) : Bool :=
  match runLevels addZero qsRev src with
  | none => false
  | some s => eqList s dst

private theorem inner_step_at (n k : ℕ) (hk : k < n) :
    OMA.S_oeis_a380414.inner n (n - k) =
      (OMA.S_oeis_a380414.q k + OMA.S_oeis_a380414.inner n (n - (k + 1))).totient := by
  have h1 : n - k = (n - (k + 1)) + 1 := by omega
  have h2 : n - ((n - (k + 1)) + 1) = k := by omega
  conv_lhs => rw [h1, OMA.S_oeis_a380414.inner, h2]

private theorem checkChunk_false_aux (lo len : ℕ) (qs : List ℕ) (src dst : List ℕ)
    (hlen : qs.length = len)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : runLevels false qs.reverse src = some dst) :
    ∀ n, lo + len ≤ n →
      OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  induction len generalizing qs src dst with
  | zero =>
    have hnil : qs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.reverse_nil, runLevels, Option.some.injEq] at hchk
    subst hchk
    intro n _ hmem
    simpa using hmem
  | succ len ih =>
    have hsplit : List.range' lo (len + 1) = List.range' lo len ++ [lo + len] := by
      have h := List.range'_append (s := lo) (m := len) (n := 1) (step := 1)
      simp only [one_mul, List.range'_one] at h
      exact h.symm
    rw [hsplit, List.map_append, List.map_singleton] at hmap
    set qs' := (List.range' lo len).map OMA.S_oeis_a380414.q
    have hrev : qs.reverse = OMA.S_oeis_a380414.q (lo + len) :: qs'.reverse := by
      rw [← hmap, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, runLevels] at hchk
    cases hst : checkStep (OMA.S_oeis_a380414.q (lo + len)) false src with
    | none => rw [hst] at hchk; cases hchk
    | some mid =>
      rw [hst] at hchk
      intro n hn hmem
      have hstep := checkStep_spec _ false src mid hst (OMA.S_oeis_a380414.inner n (n - (lo + len + 1))) (by
        simpa [add_assoc] using hmem)
      rw [← inner_step_at n (lo + len) (by omega)] at hstep
      exact ih qs' mid dst (by simp [qs']) rfl hchk n (by omega) hstep

private theorem checkChunk_false_spec (lo len : ℕ) (qs qsRev src dst : List ℕ)
    (hlen : qs.length = len) (hrev : qsRev = qs.reverse)
    (hmap : (List.range' lo len).map OMA.S_oeis_a380414.q = qs)
    (hchk : checkChunk false qsRev src dst = true) :
    ∀ n, lo + len ≤ n →
      OMA.S_oeis_a380414.inner n (n - (lo + len)) ∈ src →
      OMA.S_oeis_a380414.inner n (n - lo) ∈ dst := by
  rw [hrev] at hchk
  simp only [checkChunk] at hchk
  cases hrun : runLevels false qs.reverse src with
  | none => rw [hrun] at hchk; cases hchk
  | some s =>
    rw [hrun] at hchk
    have heq := eqList_eq s dst hchk
    subst heq
    exact checkChunk_false_aux lo len qs src s hlen hmap hrun

-- Prime power chunks (74 chunks of 15 = 1110 prime powers)

private def qChunk0 : List ℕ := [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27]
private def qRev0 : List ℕ := [27, 25, 23, 19, 17, 16, 13, 11, 9, 8, 7, 5, 4, 3, 2]
private def qChunk1 : List ℕ := [29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73]
private def qRev1 : List ℕ := [73, 71, 67, 64, 61, 59, 53, 49, 47, 43, 41, 37, 32, 31, 29]
private def qChunk2 : List ℕ := [79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131]
private def qRev2 : List ℕ := [131, 128, 127, 125, 121, 113, 109, 107, 103, 101, 97, 89, 83, 81, 79]
private def qChunk3 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199]
private def qRev3 : List ℕ := [199, 197, 193, 191, 181, 179, 173, 169, 167, 163, 157, 151, 149, 139, 137]
private def qChunk4 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277]
private def qRev4 : List ℕ := [277, 271, 269, 263, 257, 256, 251, 243, 241, 239, 233, 229, 227, 223, 211]
private def qChunk5 : List ℕ := [281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359]
private def qRev5 : List ℕ := [359, 353, 349, 347, 343, 337, 331, 317, 313, 311, 307, 293, 289, 283, 281]
private def qChunk6 : List ℕ := [361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]
private def qRev6 : List ℕ := [443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 361]
private def qChunk7 : List ℕ := [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529]
private def qRev7 : List ℕ := [529, 523, 521, 512, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449]
private def qChunk8 : List ℕ := [541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
private def qRev8 : List ℕ := [619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541]
private def qChunk9 : List ℕ := [625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def qRev9 : List ℕ := [719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 625]
private def qChunk10 : List ℕ := [727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821]
private def qRev10 : List ℕ := [821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 729, 727]
private def qChunk11 : List ℕ := [823, 827, 829, 839, 841, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911]
private def qRev11 : List ℕ := [911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 841, 839, 829, 827, 823]
private def qChunk12 : List ℕ := [919, 929, 937, 941, 947, 953, 961, 967, 971, 977, 983, 991, 997, 1009, 1013]
private def qRev12 : List ℕ := [1013, 1009, 997, 991, 983, 977, 971, 967, 961, 953, 947, 941, 937, 929, 919]
private def qChunk13 : List ℕ := [1019, 1021, 1024, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def qRev13 : List ℕ := [1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1024, 1021, 1019]
private def qChunk14 : List ℕ := [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217]
private def qRev14 : List ℕ := [1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103]
private def qChunk15 : List ℕ := [1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]
private def qRev15 : List ℕ := [1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223]
private def qChunk16 : List ℕ := [1319, 1321, 1327, 1331, 1361, 1367, 1369, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433]
private def qRev16 : List ℕ := [1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1369, 1367, 1361, 1331, 1327, 1321, 1319]
private def qChunk17 : List ℕ := [1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
private def qRev17 : List ℕ := [1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439]
private def qChunk18 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]
private def qRev18 : List ℕ := [1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543]
private def qChunk19 : List ℕ := [1627, 1637, 1657, 1663, 1667, 1669, 1681, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741]
private def qRev19 : List ℕ := [1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1681, 1669, 1667, 1663, 1657, 1637, 1627]
private def qChunk20 : List ℕ := [1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1849, 1861, 1867]
private def qRev20 : List ℕ := [1867, 1861, 1849, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747]
private def qChunk21 : List ℕ := [1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
private def qRev21 : List ℕ := [1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871]
private def qChunk22 : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2048, 2053, 2063, 2069, 2081, 2083]
private def qRev22 : List ℕ := [2083, 2081, 2069, 2063, 2053, 2048, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993]
private def qChunk23 : List ℕ := [2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2187, 2197]
private def qRev23 : List ℕ := [2197, 2187, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087]
private def qChunk24 : List ℕ := [2203, 2207, 2209, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293]
private def qRev24 : List ℕ := [2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2209, 2207, 2203]
private def qChunk25 : List ℕ := [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393]
private def qRev25 : List ℕ := [2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297]
private def qChunk26 : List ℕ := [2399, 2401, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531]
private def qRev26 : List ℕ := [2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2401, 2399]
private def qChunk27 : List ℕ := [2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659]
private def qRev27 : List ℕ := [2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539]
private def qChunk28 : List ℕ := [2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
private def qRev28 : List ℕ := [2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663]
private def qChunk29 : List ℕ := [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2809, 2819, 2833, 2837, 2843, 2851]
private def qRev29 : List ℕ := [2851, 2843, 2837, 2833, 2819, 2809, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749]
private def qChunk30 : List ℕ := [2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971]
private def qRev30 : List ℕ := [2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857]
private def qChunk31 : List ℕ := [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119]
private def qRev31 : List ℕ := [3119, 3109, 3089, 3083, 3079, 3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999]
private def qChunk32 : List ℕ := [3121, 3125, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251]
private def qRev32 : List ℕ := [3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 3169, 3167, 3163, 3137, 3125, 3121]
private def qChunk33 : List ℕ := [3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359]
private def qRev33 : List ℕ := [3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257, 3253]
private def qChunk34 : List ℕ := [3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3481]
private def qRev34 : List ℕ := [3481, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391, 3389, 3373, 3371, 3361]
private def qChunk35 : List ℕ := [3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]
private def qRev35 : List ℕ := [3583, 3581, 3571, 3559, 3557, 3547, 3541, 3539, 3533, 3529, 3527, 3517, 3511, 3499, 3491]
private def qChunk36 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701]
private def qRev36 : List ℕ := [3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643, 3637, 3631, 3623, 3617, 3613, 3607, 3593]
private def qChunk37 : List ℕ := [3709, 3719, 3721, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823]
private def qRev37 : List ℕ := [3823, 3821, 3803, 3797, 3793, 3779, 3769, 3767, 3761, 3739, 3733, 3727, 3721, 3719, 3709]
private def qChunk38 : List ℕ := [3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931]
private def qRev38 : List ℕ := [3931, 3929, 3923, 3919, 3917, 3911, 3907, 3889, 3881, 3877, 3863, 3853, 3851, 3847, 3833]
private def qChunk39 : List ℕ := [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073]
private def qRev39 : List ℕ := [4073, 4057, 4051, 4049, 4027, 4021, 4019, 4013, 4007, 4003, 4001, 3989, 3967, 3947, 3943]
private def qChunk40 : List ℕ := [4079, 4091, 4093, 4096, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201]
private def qRev40 : List ℕ := [4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4096, 4093, 4091, 4079]
private def qChunk41 : List ℕ := [4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297]
private def qRev41 : List ℕ := [4297, 4289, 4283, 4273, 4271, 4261, 4259, 4253, 4243, 4241, 4231, 4229, 4219, 4217, 4211]
private def qChunk42 : List ℕ := [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451]
private def qRev42 : List ℕ := [4451, 4447, 4441, 4423, 4421, 4409, 4397, 4391, 4373, 4363, 4357, 4349, 4339, 4337, 4327]
private def qChunk43 : List ℕ := [4457, 4463, 4481, 4483, 4489, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567]
private def qRev43 : List ℕ := [4567, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4489, 4483, 4481, 4463, 4457]
private def qChunk44 : List ℕ := [4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691]
private def qRev44 : List ℕ := [4691, 4679, 4673, 4663, 4657, 4651, 4649, 4643, 4639, 4637, 4621, 4603, 4597, 4591, 4583]
private def qChunk45 : List ℕ := [4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817]
private def qRev45 : List ℕ := [4817, 4813, 4801, 4799, 4793, 4789, 4787, 4783, 4759, 4751, 4733, 4729, 4723, 4721, 4703]
private def qChunk46 : List ℕ := [4831, 4861, 4871, 4877, 4889, 4903, 4909, 4913, 4919, 4931, 4933, 4937, 4943, 4951, 4957]
private def qRev46 : List ℕ := [4957, 4951, 4943, 4937, 4933, 4931, 4919, 4913, 4909, 4903, 4889, 4877, 4871, 4861, 4831]
private def qChunk47 : List ℕ := [4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5041, 5051, 5059]
private def qRev47 : List ℕ := [5059, 5051, 5041, 5039, 5023, 5021, 5011, 5009, 5003, 4999, 4993, 4987, 4973, 4969, 4967]
private def qChunk48 : List ℕ := [5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197]
private def qRev48 : List ℕ := [5197, 5189, 5179, 5171, 5167, 5153, 5147, 5119, 5113, 5107, 5101, 5099, 5087, 5081, 5077]
private def qChunk49 : List ℕ := [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5329, 5333]
private def qRev49 : List ℕ := [5333, 5329, 5323, 5309, 5303, 5297, 5281, 5279, 5273, 5261, 5237, 5233, 5231, 5227, 5209]
private def qChunk50 : List ℕ := [5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449]
private def qRev50 : List ℕ := [5449, 5443, 5441, 5437, 5431, 5419, 5417, 5413, 5407, 5399, 5393, 5387, 5381, 5351, 5347]
private def qChunk51 : List ℕ := [5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]
private def qRev51 : List ℕ := [5573, 5569, 5563, 5557, 5531, 5527, 5521, 5519, 5507, 5503, 5501, 5483, 5479, 5477, 5471]
private def qChunk52 : List ℕ := [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701]
private def qRev52 : List ℕ := [5701, 5693, 5689, 5683, 5669, 5659, 5657, 5653, 5651, 5647, 5641, 5639, 5623, 5591, 5581]
private def qChunk53 : List ℕ := [5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839]
private def qRev53 : List ℕ := [5839, 5827, 5821, 5813, 5807, 5801, 5791, 5783, 5779, 5749, 5743, 5741, 5737, 5717, 5711]
private def qChunk54 : List ℕ := [5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953]
private def qRev54 : List ℕ := [5953, 5939, 5927, 5923, 5903, 5897, 5881, 5879, 5869, 5867, 5861, 5857, 5851, 5849, 5843]
private def qChunk55 : List ℕ := [5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101]
private def qRev55 : List ℕ := [6101, 6091, 6089, 6079, 6073, 6067, 6053, 6047, 6043, 6037, 6029, 6011, 6007, 5987, 5981]
private def qChunk56 : List ℕ := [6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229]
private def qRev56 : List ℕ := [6229, 6221, 6217, 6211, 6203, 6199, 6197, 6173, 6163, 6151, 6143, 6133, 6131, 6121, 6113]
private def qChunk57 : List ℕ := [6241, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337]
private def qRev57 : List ℕ := [6337, 6329, 6323, 6317, 6311, 6301, 6299, 6287, 6277, 6271, 6269, 6263, 6257, 6247, 6241]
private def qChunk58 : List ℕ := [6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473]
private def qRev58 : List ℕ := [6473, 6469, 6451, 6449, 6427, 6421, 6397, 6389, 6379, 6373, 6367, 6361, 6359, 6353, 6343]
private def qChunk59 : List ℕ := [6481, 6491, 6521, 6529, 6547, 6551, 6553, 6561, 6563, 6569, 6571, 6577, 6581, 6599, 6607]
private def qRev59 : List ℕ := [6607, 6599, 6581, 6577, 6571, 6569, 6563, 6561, 6553, 6551, 6547, 6529, 6521, 6491, 6481]
private def qChunk60 : List ℕ := [6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737]
private def qRev60 : List ℕ := [6737, 6733, 6719, 6709, 6703, 6701, 6691, 6689, 6679, 6673, 6661, 6659, 6653, 6637, 6619]
private def qChunk61 : List ℕ := [6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6859, 6863]
private def qRev61 : List ℕ := [6863, 6859, 6857, 6841, 6833, 6829, 6827, 6823, 6803, 6793, 6791, 6781, 6779, 6763, 6761]
private def qChunk62 : List ℕ := [6869, 6871, 6883, 6889, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977]
private def qRev62 : List ℕ := [6977, 6971, 6967, 6961, 6959, 6949, 6947, 6917, 6911, 6907, 6899, 6889, 6883, 6871, 6869]
private def qChunk63 : List ℕ := [6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121]
private def qRev63 : List ℕ := [7121, 7109, 7103, 7079, 7069, 7057, 7043, 7039, 7027, 7019, 7013, 7001, 6997, 6991, 6983]
private def qChunk64 : List ℕ := [7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247]
private def qRev64 : List ℕ := [7247, 7243, 7237, 7229, 7219, 7213, 7211, 7207, 7193, 7187, 7177, 7159, 7151, 7129, 7127]
private def qChunk65 : List ℕ := [7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433]
private def qRev65 : List ℕ := [7433, 7417, 7411, 7393, 7369, 7351, 7349, 7333, 7331, 7321, 7309, 7307, 7297, 7283, 7253]
private def qChunk66 : List ℕ := [7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547]
private def qRev66 : List ℕ := [7547, 7541, 7537, 7529, 7523, 7517, 7507, 7499, 7489, 7487, 7481, 7477, 7459, 7457, 7451]
private def qChunk67 : List ℕ := [7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669]
private def qRev67 : List ℕ := [7669, 7649, 7643, 7639, 7621, 7607, 7603, 7591, 7589, 7583, 7577, 7573, 7561, 7559, 7549]
private def qChunk68 : List ℕ := [7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793]
private def qRev68 : List ℕ := [7793, 7789, 7759, 7757, 7753, 7741, 7727, 7723, 7717, 7703, 7699, 7691, 7687, 7681, 7673]
private def qChunk69 : List ℕ := [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7921, 7927]
private def qRev69 : List ℕ := [7927, 7921, 7919, 7907, 7901, 7883, 7879, 7877, 7873, 7867, 7853, 7841, 7829, 7823, 7817]
private def qChunk70 : List ℕ := [7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087]
private def qRev70 : List ℕ := [8087, 8081, 8069, 8059, 8053, 8039, 8017, 8011, 8009, 7993, 7963, 7951, 7949, 7937, 7933]
private def qChunk71 : List ℕ := [8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8192, 8209, 8219]
private def qRev71 : List ℕ := [8219, 8209, 8192, 8191, 8179, 8171, 8167, 8161, 8147, 8123, 8117, 8111, 8101, 8093, 8089]
private def qChunk72 : List ℕ := [8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329]
private def qRev72 : List ℕ := [8329, 8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221]
private def qChunk73 : List ℕ := [8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501]
private def qRev73 : List ℕ := [8501, 8467, 8461, 8447, 8443, 8431, 8429, 8423, 8419, 8389, 8387, 8377, 8369, 8363, 8353]
private theorem checkQ0 : checkQList 0 qChunk0 = true := by decide +kernel
private theorem checkQ1 : checkQList 27 qChunk1 = true := by decide +kernel
private theorem checkQ2 : checkQList 73 qChunk2 = true := by decide +kernel
private theorem checkQ3 : checkQList 131 qChunk3 = true := by decide +kernel
private theorem checkQ4 : checkQList 199 qChunk4 = true := by decide +kernel
private theorem checkQ5 : checkQList 277 qChunk5 = true := by decide +kernel
private theorem checkQ6 : checkQList 359 qChunk6 = true := by decide +kernel
private theorem checkQ7 : checkQList 443 qChunk7 = true := by decide +kernel
private theorem checkQ8 : checkQList 529 qChunk8 = true := by decide +kernel
private theorem checkQ9 : checkQList 619 qChunk9 = true := by decide +kernel
private theorem checkQ10 : checkQList 719 qChunk10 = true := by decide +kernel
private theorem checkQ11 : checkQList 821 qChunk11 = true := by decide +kernel
private theorem checkQ12 : checkQList 911 qChunk12 = true := by decide +kernel
private theorem checkQ13 : checkQList 1013 qChunk13 = true := by decide +kernel
private theorem checkQ14 : checkQList 1097 qChunk14 = true := by decide +kernel
private theorem checkQ15 : checkQList 1217 qChunk15 = true := by decide +kernel
private theorem checkQ16 : checkQList 1307 qChunk16 = true := by decide +kernel
private theorem checkQ17 : checkQList 1433 qChunk17 = true := by decide +kernel
private theorem checkQ18 : checkQList 1531 qChunk18 = true := by decide +kernel
private theorem checkQ19 : checkQList 1621 qChunk19 = true := by decide +kernel
private theorem checkQ20 : checkQList 1741 qChunk20 = true := by decide +kernel
private theorem checkQ21 : checkQList 1867 qChunk21 = true := by decide +kernel
private theorem checkQ22 : checkQList 1987 qChunk22 = true := by decide +kernel
private theorem checkQ23 : checkQList 2083 qChunk23 = true := by decide +kernel
private theorem checkQ24 : checkQList 2197 qChunk24 = true := by decide +kernel
private theorem checkQ25 : checkQList 2293 qChunk25 = true := by decide +kernel
private theorem checkQ26 : checkQList 2393 qChunk26 = true := by decide +kernel
private theorem checkQ27 : checkQList 2531 qChunk27 = true := by decide +kernel
private theorem checkQ28 : checkQList 2659 qChunk28 = true := by decide +kernel
private theorem checkQ29 : checkQList 2741 qChunk29 = true := by decide +kernel
private theorem checkQ30 : checkQList 2851 qChunk30 = true := by decide +kernel
private theorem checkQ31 : checkQList 2971 qChunk31 = true := by decide +kernel
private theorem checkQ32 : checkQList 3119 qChunk32 = true := by decide +kernel
private theorem checkQ33 : checkQList 3251 qChunk33 = true := by decide +kernel
private theorem checkQ34 : checkQList 3359 qChunk34 = true := by decide +kernel
private theorem checkQ35 : checkQList 3481 qChunk35 = true := by decide +kernel
private theorem checkQ36 : checkQList 3583 qChunk36 = true := by decide +kernel
private theorem checkQ37 : checkQList 3701 qChunk37 = true := by decide +kernel
private theorem checkQ38 : checkQList 3823 qChunk38 = true := by decide +kernel
private theorem checkQ39 : checkQList 3931 qChunk39 = true := by decide +kernel
private theorem checkQ40 : checkQList 4073 qChunk40 = true := by decide +kernel
private theorem checkQ41 : checkQList 4201 qChunk41 = true := by decide +kernel
private theorem checkQ42 : checkQList 4297 qChunk42 = true := by decide +kernel
private theorem checkQ43 : checkQList 4451 qChunk43 = true := by decide +kernel
private theorem checkQ44 : checkQList 4567 qChunk44 = true := by decide +kernel
private theorem checkQ45 : checkQList 4691 qChunk45 = true := by decide +kernel
private theorem checkQ46 : checkQList 4817 qChunk46 = true := by decide +kernel
private theorem checkQ47 : checkQList 4957 qChunk47 = true := by decide +kernel
private theorem checkQ48 : checkQList 5059 qChunk48 = true := by decide +kernel
private theorem checkQ49 : checkQList 5197 qChunk49 = true := by decide +kernel
private theorem checkQ50 : checkQList 5333 qChunk50 = true := by decide +kernel
private theorem checkQ51 : checkQList 5449 qChunk51 = true := by decide +kernel
private theorem checkQ52 : checkQList 5573 qChunk52 = true := by decide +kernel
private theorem checkQ53 : checkQList 5701 qChunk53 = true := by decide +kernel
private theorem checkQ54 : checkQList 5839 qChunk54 = true := by decide +kernel
private theorem checkQ55 : checkQList 5953 qChunk55 = true := by decide +kernel
private theorem checkQ56 : checkQList 6101 qChunk56 = true := by decide +kernel
private theorem checkQ57 : checkQList 6229 qChunk57 = true := by decide +kernel
private theorem checkQ58 : checkQList 6337 qChunk58 = true := by decide +kernel
private theorem checkQ59 : checkQList 6473 qChunk59 = true := by decide +kernel
private theorem checkQ60 : checkQList 6607 qChunk60 = true := by decide +kernel
private theorem checkQ61 : checkQList 6737 qChunk61 = true := by decide +kernel
private theorem checkQ62 : checkQList 6863 qChunk62 = true := by decide +kernel
private theorem checkQ63 : checkQList 6977 qChunk63 = true := by decide +kernel
private theorem checkQ64 : checkQList 7121 qChunk64 = true := by decide +kernel
private theorem checkQ65 : checkQList 7247 qChunk65 = true := by decide +kernel
private theorem checkQ66 : checkQList 7433 qChunk66 = true := by decide +kernel
private theorem checkQ67 : checkQList 7547 qChunk67 = true := by decide +kernel
private theorem checkQ68 : checkQList 7669 qChunk68 = true := by decide +kernel
private theorem checkQ69 : checkQList 7793 qChunk69 = true := by decide +kernel
private theorem checkQ70 : checkQList 7927 qChunk70 = true := by decide +kernel
private theorem checkQ71 : checkQList 8087 qChunk71 = true := by decide +kernel
private theorem checkQ72 : checkQList 8219 qChunk72 = true := by decide +kernel
private theorem checkQ73 : checkQList 8329 qChunk73 = true := by decide +kernel

private theorem hcnt_0 : Nat.count IsPrimePow (0 + 1) = 0 := by
  rw [Nat.count_succ, Nat.count_zero, if_neg not_isPrimePow_zero]

private theorem qStep0 : (List.range' 0 15).map OMA.S_oeis_a380414.q = qChunk0 ∧ Nat.count IsPrimePow (27 + 1) = 15 := by
  exact checkQList_map 0 0 15 27 qChunk0 rfl rfl hcnt_0 checkQ0
private theorem qStep1 : (List.range' 15 15).map OMA.S_oeis_a380414.q = qChunk1 ∧ Nat.count IsPrimePow (73 + 1) = 30 := by
  exact checkQList_map 27 15 15 73 qChunk1 rfl rfl qStep0.2 checkQ1
private theorem qStep2 : (List.range' 30 15).map OMA.S_oeis_a380414.q = qChunk2 ∧ Nat.count IsPrimePow (131 + 1) = 45 := by
  exact checkQList_map 73 30 15 131 qChunk2 rfl rfl qStep1.2 checkQ2
private theorem qStep3 : (List.range' 45 15).map OMA.S_oeis_a380414.q = qChunk3 ∧ Nat.count IsPrimePow (199 + 1) = 60 := by
  exact checkQList_map 131 45 15 199 qChunk3 rfl rfl qStep2.2 checkQ3
private theorem qStep4 : (List.range' 60 15).map OMA.S_oeis_a380414.q = qChunk4 ∧ Nat.count IsPrimePow (277 + 1) = 75 := by
  exact checkQList_map 199 60 15 277 qChunk4 rfl rfl qStep3.2 checkQ4
private theorem qStep5 : (List.range' 75 15).map OMA.S_oeis_a380414.q = qChunk5 ∧ Nat.count IsPrimePow (359 + 1) = 90 := by
  exact checkQList_map 277 75 15 359 qChunk5 rfl rfl qStep4.2 checkQ5
private theorem qStep6 : (List.range' 90 15).map OMA.S_oeis_a380414.q = qChunk6 ∧ Nat.count IsPrimePow (443 + 1) = 105 := by
  exact checkQList_map 359 90 15 443 qChunk6 rfl rfl qStep5.2 checkQ6
private theorem qStep7 : (List.range' 105 15).map OMA.S_oeis_a380414.q = qChunk7 ∧ Nat.count IsPrimePow (529 + 1) = 120 := by
  exact checkQList_map 443 105 15 529 qChunk7 rfl rfl qStep6.2 checkQ7
private theorem qStep8 : (List.range' 120 15).map OMA.S_oeis_a380414.q = qChunk8 ∧ Nat.count IsPrimePow (619 + 1) = 135 := by
  exact checkQList_map 529 120 15 619 qChunk8 rfl rfl qStep7.2 checkQ8
private theorem qStep9 : (List.range' 135 15).map OMA.S_oeis_a380414.q = qChunk9 ∧ Nat.count IsPrimePow (719 + 1) = 150 := by
  exact checkQList_map 619 135 15 719 qChunk9 rfl rfl qStep8.2 checkQ9
private theorem qStep10 : (List.range' 150 15).map OMA.S_oeis_a380414.q = qChunk10 ∧ Nat.count IsPrimePow (821 + 1) = 165 := by
  exact checkQList_map 719 150 15 821 qChunk10 rfl rfl qStep9.2 checkQ10
private theorem qStep11 : (List.range' 165 15).map OMA.S_oeis_a380414.q = qChunk11 ∧ Nat.count IsPrimePow (911 + 1) = 180 := by
  exact checkQList_map 821 165 15 911 qChunk11 rfl rfl qStep10.2 checkQ11
private theorem qStep12 : (List.range' 180 15).map OMA.S_oeis_a380414.q = qChunk12 ∧ Nat.count IsPrimePow (1013 + 1) = 195 := by
  exact checkQList_map 911 180 15 1013 qChunk12 rfl rfl qStep11.2 checkQ12
private theorem qStep13 : (List.range' 195 15).map OMA.S_oeis_a380414.q = qChunk13 ∧ Nat.count IsPrimePow (1097 + 1) = 210 := by
  exact checkQList_map 1013 195 15 1097 qChunk13 rfl rfl qStep12.2 checkQ13
private theorem qStep14 : (List.range' 210 15).map OMA.S_oeis_a380414.q = qChunk14 ∧ Nat.count IsPrimePow (1217 + 1) = 225 := by
  exact checkQList_map 1097 210 15 1217 qChunk14 rfl rfl qStep13.2 checkQ14
private theorem qStep15 : (List.range' 225 15).map OMA.S_oeis_a380414.q = qChunk15 ∧ Nat.count IsPrimePow (1307 + 1) = 240 := by
  exact checkQList_map 1217 225 15 1307 qChunk15 rfl rfl qStep14.2 checkQ15
private theorem qStep16 : (List.range' 240 15).map OMA.S_oeis_a380414.q = qChunk16 ∧ Nat.count IsPrimePow (1433 + 1) = 255 := by
  exact checkQList_map 1307 240 15 1433 qChunk16 rfl rfl qStep15.2 checkQ16
private theorem qStep17 : (List.range' 255 15).map OMA.S_oeis_a380414.q = qChunk17 ∧ Nat.count IsPrimePow (1531 + 1) = 270 := by
  exact checkQList_map 1433 255 15 1531 qChunk17 rfl rfl qStep16.2 checkQ17
private theorem qStep18 : (List.range' 270 15).map OMA.S_oeis_a380414.q = qChunk18 ∧ Nat.count IsPrimePow (1621 + 1) = 285 := by
  exact checkQList_map 1531 270 15 1621 qChunk18 rfl rfl qStep17.2 checkQ18
private theorem qStep19 : (List.range' 285 15).map OMA.S_oeis_a380414.q = qChunk19 ∧ Nat.count IsPrimePow (1741 + 1) = 300 := by
  exact checkQList_map 1621 285 15 1741 qChunk19 rfl rfl qStep18.2 checkQ19
private theorem qStep20 : (List.range' 300 15).map OMA.S_oeis_a380414.q = qChunk20 ∧ Nat.count IsPrimePow (1867 + 1) = 315 := by
  exact checkQList_map 1741 300 15 1867 qChunk20 rfl rfl qStep19.2 checkQ20
private theorem qStep21 : (List.range' 315 15).map OMA.S_oeis_a380414.q = qChunk21 ∧ Nat.count IsPrimePow (1987 + 1) = 330 := by
  exact checkQList_map 1867 315 15 1987 qChunk21 rfl rfl qStep20.2 checkQ21
private theorem qStep22 : (List.range' 330 15).map OMA.S_oeis_a380414.q = qChunk22 ∧ Nat.count IsPrimePow (2083 + 1) = 345 := by
  exact checkQList_map 1987 330 15 2083 qChunk22 rfl rfl qStep21.2 checkQ22
private theorem qStep23 : (List.range' 345 15).map OMA.S_oeis_a380414.q = qChunk23 ∧ Nat.count IsPrimePow (2197 + 1) = 360 := by
  exact checkQList_map 2083 345 15 2197 qChunk23 rfl rfl qStep22.2 checkQ23
private theorem qStep24 : (List.range' 360 15).map OMA.S_oeis_a380414.q = qChunk24 ∧ Nat.count IsPrimePow (2293 + 1) = 375 := by
  exact checkQList_map 2197 360 15 2293 qChunk24 rfl rfl qStep23.2 checkQ24
private theorem qStep25 : (List.range' 375 15).map OMA.S_oeis_a380414.q = qChunk25 ∧ Nat.count IsPrimePow (2393 + 1) = 390 := by
  exact checkQList_map 2293 375 15 2393 qChunk25 rfl rfl qStep24.2 checkQ25
private theorem qStep26 : (List.range' 390 15).map OMA.S_oeis_a380414.q = qChunk26 ∧ Nat.count IsPrimePow (2531 + 1) = 405 := by
  exact checkQList_map 2393 390 15 2531 qChunk26 rfl rfl qStep25.2 checkQ26
private theorem qStep27 : (List.range' 405 15).map OMA.S_oeis_a380414.q = qChunk27 ∧ Nat.count IsPrimePow (2659 + 1) = 420 := by
  exact checkQList_map 2531 405 15 2659 qChunk27 rfl rfl qStep26.2 checkQ27
private theorem qStep28 : (List.range' 420 15).map OMA.S_oeis_a380414.q = qChunk28 ∧ Nat.count IsPrimePow (2741 + 1) = 435 := by
  exact checkQList_map 2659 420 15 2741 qChunk28 rfl rfl qStep27.2 checkQ28
private theorem qStep29 : (List.range' 435 15).map OMA.S_oeis_a380414.q = qChunk29 ∧ Nat.count IsPrimePow (2851 + 1) = 450 := by
  exact checkQList_map 2741 435 15 2851 qChunk29 rfl rfl qStep28.2 checkQ29
private theorem qStep30 : (List.range' 450 15).map OMA.S_oeis_a380414.q = qChunk30 ∧ Nat.count IsPrimePow (2971 + 1) = 465 := by
  exact checkQList_map 2851 450 15 2971 qChunk30 rfl rfl qStep29.2 checkQ30
private theorem qStep31 : (List.range' 465 15).map OMA.S_oeis_a380414.q = qChunk31 ∧ Nat.count IsPrimePow (3119 + 1) = 480 := by
  exact checkQList_map 2971 465 15 3119 qChunk31 rfl rfl qStep30.2 checkQ31
private theorem qStep32 : (List.range' 480 15).map OMA.S_oeis_a380414.q = qChunk32 ∧ Nat.count IsPrimePow (3251 + 1) = 495 := by
  exact checkQList_map 3119 480 15 3251 qChunk32 rfl rfl qStep31.2 checkQ32
private theorem qStep33 : (List.range' 495 15).map OMA.S_oeis_a380414.q = qChunk33 ∧ Nat.count IsPrimePow (3359 + 1) = 510 := by
  exact checkQList_map 3251 495 15 3359 qChunk33 rfl rfl qStep32.2 checkQ33
private theorem qStep34 : (List.range' 510 15).map OMA.S_oeis_a380414.q = qChunk34 ∧ Nat.count IsPrimePow (3481 + 1) = 525 := by
  exact checkQList_map 3359 510 15 3481 qChunk34 rfl rfl qStep33.2 checkQ34
private theorem qStep35 : (List.range' 525 15).map OMA.S_oeis_a380414.q = qChunk35 ∧ Nat.count IsPrimePow (3583 + 1) = 540 := by
  exact checkQList_map 3481 525 15 3583 qChunk35 rfl rfl qStep34.2 checkQ35
private theorem qStep36 : (List.range' 540 15).map OMA.S_oeis_a380414.q = qChunk36 ∧ Nat.count IsPrimePow (3701 + 1) = 555 := by
  exact checkQList_map 3583 540 15 3701 qChunk36 rfl rfl qStep35.2 checkQ36
private theorem qStep37 : (List.range' 555 15).map OMA.S_oeis_a380414.q = qChunk37 ∧ Nat.count IsPrimePow (3823 + 1) = 570 := by
  exact checkQList_map 3701 555 15 3823 qChunk37 rfl rfl qStep36.2 checkQ37
private theorem qStep38 : (List.range' 570 15).map OMA.S_oeis_a380414.q = qChunk38 ∧ Nat.count IsPrimePow (3931 + 1) = 585 := by
  exact checkQList_map 3823 570 15 3931 qChunk38 rfl rfl qStep37.2 checkQ38
private theorem qStep39 : (List.range' 585 15).map OMA.S_oeis_a380414.q = qChunk39 ∧ Nat.count IsPrimePow (4073 + 1) = 600 := by
  exact checkQList_map 3931 585 15 4073 qChunk39 rfl rfl qStep38.2 checkQ39
private theorem qStep40 : (List.range' 600 15).map OMA.S_oeis_a380414.q = qChunk40 ∧ Nat.count IsPrimePow (4201 + 1) = 615 := by
  exact checkQList_map 4073 600 15 4201 qChunk40 rfl rfl qStep39.2 checkQ40
private theorem qStep41 : (List.range' 615 15).map OMA.S_oeis_a380414.q = qChunk41 ∧ Nat.count IsPrimePow (4297 + 1) = 630 := by
  exact checkQList_map 4201 615 15 4297 qChunk41 rfl rfl qStep40.2 checkQ41
private theorem qStep42 : (List.range' 630 15).map OMA.S_oeis_a380414.q = qChunk42 ∧ Nat.count IsPrimePow (4451 + 1) = 645 := by
  exact checkQList_map 4297 630 15 4451 qChunk42 rfl rfl qStep41.2 checkQ42
private theorem qStep43 : (List.range' 645 15).map OMA.S_oeis_a380414.q = qChunk43 ∧ Nat.count IsPrimePow (4567 + 1) = 660 := by
  exact checkQList_map 4451 645 15 4567 qChunk43 rfl rfl qStep42.2 checkQ43
private theorem qStep44 : (List.range' 660 15).map OMA.S_oeis_a380414.q = qChunk44 ∧ Nat.count IsPrimePow (4691 + 1) = 675 := by
  exact checkQList_map 4567 660 15 4691 qChunk44 rfl rfl qStep43.2 checkQ44
private theorem qStep45 : (List.range' 675 15).map OMA.S_oeis_a380414.q = qChunk45 ∧ Nat.count IsPrimePow (4817 + 1) = 690 := by
  exact checkQList_map 4691 675 15 4817 qChunk45 rfl rfl qStep44.2 checkQ45
private theorem qStep46 : (List.range' 690 15).map OMA.S_oeis_a380414.q = qChunk46 ∧ Nat.count IsPrimePow (4957 + 1) = 705 := by
  exact checkQList_map 4817 690 15 4957 qChunk46 rfl rfl qStep45.2 checkQ46
private theorem qStep47 : (List.range' 705 15).map OMA.S_oeis_a380414.q = qChunk47 ∧ Nat.count IsPrimePow (5059 + 1) = 720 := by
  exact checkQList_map 4957 705 15 5059 qChunk47 rfl rfl qStep46.2 checkQ47
private theorem qStep48 : (List.range' 720 15).map OMA.S_oeis_a380414.q = qChunk48 ∧ Nat.count IsPrimePow (5197 + 1) = 735 := by
  exact checkQList_map 5059 720 15 5197 qChunk48 rfl rfl qStep47.2 checkQ48
private theorem qStep49 : (List.range' 735 15).map OMA.S_oeis_a380414.q = qChunk49 ∧ Nat.count IsPrimePow (5333 + 1) = 750 := by
  exact checkQList_map 5197 735 15 5333 qChunk49 rfl rfl qStep48.2 checkQ49
private theorem qStep50 : (List.range' 750 15).map OMA.S_oeis_a380414.q = qChunk50 ∧ Nat.count IsPrimePow (5449 + 1) = 765 := by
  exact checkQList_map 5333 750 15 5449 qChunk50 rfl rfl qStep49.2 checkQ50
private theorem qStep51 : (List.range' 765 15).map OMA.S_oeis_a380414.q = qChunk51 ∧ Nat.count IsPrimePow (5573 + 1) = 780 := by
  exact checkQList_map 5449 765 15 5573 qChunk51 rfl rfl qStep50.2 checkQ51
private theorem qStep52 : (List.range' 780 15).map OMA.S_oeis_a380414.q = qChunk52 ∧ Nat.count IsPrimePow (5701 + 1) = 795 := by
  exact checkQList_map 5573 780 15 5701 qChunk52 rfl rfl qStep51.2 checkQ52
private theorem qStep53 : (List.range' 795 15).map OMA.S_oeis_a380414.q = qChunk53 ∧ Nat.count IsPrimePow (5839 + 1) = 810 := by
  exact checkQList_map 5701 795 15 5839 qChunk53 rfl rfl qStep52.2 checkQ53
private theorem qStep54 : (List.range' 810 15).map OMA.S_oeis_a380414.q = qChunk54 ∧ Nat.count IsPrimePow (5953 + 1) = 825 := by
  exact checkQList_map 5839 810 15 5953 qChunk54 rfl rfl qStep53.2 checkQ54
private theorem qStep55 : (List.range' 825 15).map OMA.S_oeis_a380414.q = qChunk55 ∧ Nat.count IsPrimePow (6101 + 1) = 840 := by
  exact checkQList_map 5953 825 15 6101 qChunk55 rfl rfl qStep54.2 checkQ55
private theorem qStep56 : (List.range' 840 15).map OMA.S_oeis_a380414.q = qChunk56 ∧ Nat.count IsPrimePow (6229 + 1) = 855 := by
  exact checkQList_map 6101 840 15 6229 qChunk56 rfl rfl qStep55.2 checkQ56
private theorem qStep57 : (List.range' 855 15).map OMA.S_oeis_a380414.q = qChunk57 ∧ Nat.count IsPrimePow (6337 + 1) = 870 := by
  exact checkQList_map 6229 855 15 6337 qChunk57 rfl rfl qStep56.2 checkQ57
private theorem qStep58 : (List.range' 870 15).map OMA.S_oeis_a380414.q = qChunk58 ∧ Nat.count IsPrimePow (6473 + 1) = 885 := by
  exact checkQList_map 6337 870 15 6473 qChunk58 rfl rfl qStep57.2 checkQ58
private theorem qStep59 : (List.range' 885 15).map OMA.S_oeis_a380414.q = qChunk59 ∧ Nat.count IsPrimePow (6607 + 1) = 900 := by
  exact checkQList_map 6473 885 15 6607 qChunk59 rfl rfl qStep58.2 checkQ59
private theorem qStep60 : (List.range' 900 15).map OMA.S_oeis_a380414.q = qChunk60 ∧ Nat.count IsPrimePow (6737 + 1) = 915 := by
  exact checkQList_map 6607 900 15 6737 qChunk60 rfl rfl qStep59.2 checkQ60
private theorem qStep61 : (List.range' 915 15).map OMA.S_oeis_a380414.q = qChunk61 ∧ Nat.count IsPrimePow (6863 + 1) = 930 := by
  exact checkQList_map 6737 915 15 6863 qChunk61 rfl rfl qStep60.2 checkQ61
private theorem qStep62 : (List.range' 930 15).map OMA.S_oeis_a380414.q = qChunk62 ∧ Nat.count IsPrimePow (6977 + 1) = 945 := by
  exact checkQList_map 6863 930 15 6977 qChunk62 rfl rfl qStep61.2 checkQ62
private theorem qStep63 : (List.range' 945 15).map OMA.S_oeis_a380414.q = qChunk63 ∧ Nat.count IsPrimePow (7121 + 1) = 960 := by
  exact checkQList_map 6977 945 15 7121 qChunk63 rfl rfl qStep62.2 checkQ63
private theorem qStep64 : (List.range' 960 15).map OMA.S_oeis_a380414.q = qChunk64 ∧ Nat.count IsPrimePow (7247 + 1) = 975 := by
  exact checkQList_map 7121 960 15 7247 qChunk64 rfl rfl qStep63.2 checkQ64
private theorem qStep65 : (List.range' 975 15).map OMA.S_oeis_a380414.q = qChunk65 ∧ Nat.count IsPrimePow (7433 + 1) = 990 := by
  exact checkQList_map 7247 975 15 7433 qChunk65 rfl rfl qStep64.2 checkQ65
private theorem qStep66 : (List.range' 990 15).map OMA.S_oeis_a380414.q = qChunk66 ∧ Nat.count IsPrimePow (7547 + 1) = 1005 := by
  exact checkQList_map 7433 990 15 7547 qChunk66 rfl rfl qStep65.2 checkQ66
private theorem qStep67 : (List.range' 1005 15).map OMA.S_oeis_a380414.q = qChunk67 ∧ Nat.count IsPrimePow (7669 + 1) = 1020 := by
  exact checkQList_map 7547 1005 15 7669 qChunk67 rfl rfl qStep66.2 checkQ67
private theorem qStep68 : (List.range' 1020 15).map OMA.S_oeis_a380414.q = qChunk68 ∧ Nat.count IsPrimePow (7793 + 1) = 1035 := by
  exact checkQList_map 7669 1020 15 7793 qChunk68 rfl rfl qStep67.2 checkQ68
private theorem qStep69 : (List.range' 1035 15).map OMA.S_oeis_a380414.q = qChunk69 ∧ Nat.count IsPrimePow (7927 + 1) = 1050 := by
  exact checkQList_map 7793 1035 15 7927 qChunk69 rfl rfl qStep68.2 checkQ69
private theorem qStep70 : (List.range' 1050 15).map OMA.S_oeis_a380414.q = qChunk70 ∧ Nat.count IsPrimePow (8087 + 1) = 1065 := by
  exact checkQList_map 7927 1050 15 8087 qChunk70 rfl rfl qStep69.2 checkQ70
private theorem qStep71 : (List.range' 1065 15).map OMA.S_oeis_a380414.q = qChunk71 ∧ Nat.count IsPrimePow (8219 + 1) = 1080 := by
  exact checkQList_map 8087 1065 15 8219 qChunk71 rfl rfl qStep70.2 checkQ71
private theorem qStep72 : (List.range' 1080 15).map OMA.S_oeis_a380414.q = qChunk72 ∧ Nat.count IsPrimePow (8329 + 1) = 1095 := by
  exact checkQList_map 8219 1080 15 8329 qChunk72 rfl rfl qStep71.2 checkQ72
private theorem qStep73 : (List.range' 1095 15).map OMA.S_oeis_a380414.q = qChunk73 ∧ Nat.count IsPrimePow (8501 + 1) = 1110 := by
  exact checkQList_map 8329 1095 15 8501 qChunk73 rfl rfl qStep72.2 checkQ73

-- At block i, the last 1110 - 15*i totients have been evaluated.
private def checkpoint0 : List ℕ := [4]
private def checkpoint1 : List ℕ := [108]
private def checkpoint2 : List ℕ := [366]
private def checkpoint3 : List ℕ := [1216]
private def checkpoint4 : List ℕ := [1866]
private def checkpoint5 : List ℕ := [2244]
private def checkpoint6 : List ℕ := [3384]
private def checkpoint7 : List ℕ := [1940]
private def checkpoint8 : List ℕ := [2368]
private def checkpoint9 : List ℕ := [4566]
private def checkpoint10 : List ℕ := [3672]
private def checkpoint11 : List ℕ := [5646]
private def checkpoint12 : List ℕ := [3168]
private def checkpoint13 : List ℕ := [6760]
private def checkpoint14 : List ℕ := [6512]
private def checkpoint15 : List ℕ := [12456]
private def checkpoint16 : List ℕ := [14758]
private def checkpoint17 : List ℕ := [6120]
private def checkpoint18 : List ℕ := [3264]
private def checkpoint19 : List ℕ := [7856]
private def checkpoint20 : List ℕ := [9520]
private def checkpoint21 : List ℕ := [6648]
private def checkpoint22 : List ℕ := [9000]
private def checkpoint23 : List ℕ := [15550]
private def checkpoint24 : List ℕ := [15912]
private def checkpoint25 : List ℕ := [24676]
private def checkpoint26 : List ℕ := [21576]
private def checkpoint27 : List ℕ := [18720]
private def checkpoint28 : List ℕ := [24808]
private def checkpoint29 : List ℕ := [20160]
private def checkpoint30 : List ℕ := [26220]
private def checkpoint31 : List ℕ := [19008]
private def checkpoint32 : List ℕ := [11664]
private def checkpoint33 : List ℕ := [26172]
private def checkpoint34 : List ℕ := [39238]
private def checkpoint35 : List ℕ := [16228]
private def checkpoint36 : List ℕ := [22224]
private def checkpoint37 : List ℕ := [28572]
private def checkpoint38 : List ℕ := [38692]
private def checkpoint39 : List ℕ := [22176]
private def checkpoint40 : List ℕ := [14400]
private def checkpoint41 : List ℕ := [43512]
private def checkpoint42 : List ℕ := [38038]
private def checkpoint43 : List ℕ := [27600]
private def checkpoint44 : List ℕ := [48370]
private def checkpoint45 : List ℕ := [63742]
private def checkpoint46 : List ℕ := [44542]
private def checkpoint47 : List ℕ := [29878]
private def checkpoint48 : List ℕ := [27240]
private def checkpoint49 : List ℕ := [34452]
private def checkpoint50 : List ℕ := [28160]
private def checkpoint51 : List ℕ := [24096]
private def checkpoint52 : List ℕ := [23232]
private def checkpoint53 : List ℕ := [52992]
private def checkpoint54 : List ℕ := [49738]
private def checkpoint55 : List ℕ := [38448]
private def checkpoint56 : List ℕ := [28820]
private def checkpoint57 : List ℕ := [32692]
private def checkpoint58 : List ℕ := [41592]
private def checkpoint59 : List ℕ := [44464]
private def checkpoint60 : List ℕ := [49056]
private def checkpoint61 : List ℕ := [58772]
private def checkpoint62 : List ℕ := [43596]
private def checkpoint63 : List ℕ := [49296]
private def checkpoint64 : List ℕ := [37400]
private def checkpoint65 : List ℕ := [55488]
private def checkpoint66 : List ℕ := [36480]
private def checkpoint67 : List ℕ := [55680]
private def checkpoint68 : List ℕ := [53992]
private def checkpoint69 : List ℕ := [29472]
private def checkpoint70 : List ℕ := [48160]
private def checkpoint71 : List ℕ := [48756]
private def checkpoint72 : List ℕ := [60720]
private def checkpoint73 : List ℕ := [74424]
private def checkpoint74 : List ℕ := [0]
private theorem pass73 : checkChunk false qRev73 checkpoint74 checkpoint73 = true := by decide +kernel
private theorem pass72 : checkChunk false qRev72 checkpoint73 checkpoint72 = true := by decide +kernel
private theorem pass71 : checkChunk false qRev71 checkpoint72 checkpoint71 = true := by decide +kernel
private theorem pass70 : checkChunk false qRev70 checkpoint71 checkpoint70 = true := by decide +kernel
private theorem pass69 : checkChunk false qRev69 checkpoint70 checkpoint69 = true := by decide +kernel
private theorem pass68 : checkChunk false qRev68 checkpoint69 checkpoint68 = true := by decide +kernel
private theorem pass67 : checkChunk false qRev67 checkpoint68 checkpoint67 = true := by decide +kernel
private theorem pass66 : checkChunk false qRev66 checkpoint67 checkpoint66 = true := by decide +kernel
private theorem pass65 : checkChunk false qRev65 checkpoint66 checkpoint65 = true := by decide +kernel
private theorem pass64 : checkChunk false qRev64 checkpoint65 checkpoint64 = true := by decide +kernel
private theorem pass63 : checkChunk false qRev63 checkpoint64 checkpoint63 = true := by decide +kernel
private theorem pass62 : checkChunk false qRev62 checkpoint63 checkpoint62 = true := by decide +kernel
private theorem pass61 : checkChunk false qRev61 checkpoint62 checkpoint61 = true := by decide +kernel
private theorem pass60 : checkChunk false qRev60 checkpoint61 checkpoint60 = true := by decide +kernel
private theorem pass59 : checkChunk false qRev59 checkpoint60 checkpoint59 = true := by decide +kernel
private theorem pass58 : checkChunk false qRev58 checkpoint59 checkpoint58 = true := by decide +kernel
private theorem pass57 : checkChunk false qRev57 checkpoint58 checkpoint57 = true := by decide +kernel
private theorem pass56 : checkChunk false qRev56 checkpoint57 checkpoint56 = true := by decide +kernel
private theorem pass55 : checkChunk false qRev55 checkpoint56 checkpoint55 = true := by decide +kernel
private theorem pass54 : checkChunk false qRev54 checkpoint55 checkpoint54 = true := by decide +kernel
private theorem pass53 : checkChunk false qRev53 checkpoint54 checkpoint53 = true := by decide +kernel
private theorem pass52 : checkChunk false qRev52 checkpoint53 checkpoint52 = true := by decide +kernel
private theorem pass51 : checkChunk false qRev51 checkpoint52 checkpoint51 = true := by decide +kernel
private theorem pass50 : checkChunk false qRev50 checkpoint51 checkpoint50 = true := by decide +kernel
private theorem pass49 : checkChunk false qRev49 checkpoint50 checkpoint49 = true := by decide +kernel
private theorem pass48 : checkChunk false qRev48 checkpoint49 checkpoint48 = true := by decide +kernel
private theorem pass47 : checkChunk false qRev47 checkpoint48 checkpoint47 = true := by decide +kernel
private theorem pass46 : checkChunk false qRev46 checkpoint47 checkpoint46 = true := by decide +kernel
private theorem pass45 : checkChunk false qRev45 checkpoint46 checkpoint45 = true := by decide +kernel
private theorem pass44 : checkChunk false qRev44 checkpoint45 checkpoint44 = true := by decide +kernel
private theorem pass43 : checkChunk false qRev43 checkpoint44 checkpoint43 = true := by decide +kernel
private theorem pass42 : checkChunk false qRev42 checkpoint43 checkpoint42 = true := by decide +kernel
private theorem pass41 : checkChunk false qRev41 checkpoint42 checkpoint41 = true := by decide +kernel
private theorem pass40 : checkChunk false qRev40 checkpoint41 checkpoint40 = true := by decide +kernel
private theorem pass39 : checkChunk false qRev39 checkpoint40 checkpoint39 = true := by decide +kernel
private theorem pass38 : checkChunk false qRev38 checkpoint39 checkpoint38 = true := by decide +kernel
private theorem pass37 : checkChunk false qRev37 checkpoint38 checkpoint37 = true := by decide +kernel
private theorem pass36 : checkChunk false qRev36 checkpoint37 checkpoint36 = true := by decide +kernel
private theorem pass35 : checkChunk false qRev35 checkpoint36 checkpoint35 = true := by decide +kernel
private theorem pass34 : checkChunk false qRev34 checkpoint35 checkpoint34 = true := by decide +kernel
private theorem pass33 : checkChunk false qRev33 checkpoint34 checkpoint33 = true := by decide +kernel
private theorem pass32 : checkChunk false qRev32 checkpoint33 checkpoint32 = true := by decide +kernel
private theorem pass31 : checkChunk false qRev31 checkpoint32 checkpoint31 = true := by decide +kernel
private theorem pass30 : checkChunk false qRev30 checkpoint31 checkpoint30 = true := by decide +kernel
private theorem pass29 : checkChunk false qRev29 checkpoint30 checkpoint29 = true := by decide +kernel
private theorem pass28 : checkChunk false qRev28 checkpoint29 checkpoint28 = true := by decide +kernel
private theorem pass27 : checkChunk false qRev27 checkpoint28 checkpoint27 = true := by decide +kernel
private theorem pass26 : checkChunk false qRev26 checkpoint27 checkpoint26 = true := by decide +kernel
private theorem pass25 : checkChunk false qRev25 checkpoint26 checkpoint25 = true := by decide +kernel
private theorem pass24 : checkChunk false qRev24 checkpoint25 checkpoint24 = true := by decide +kernel
private theorem pass23 : checkChunk false qRev23 checkpoint24 checkpoint23 = true := by decide +kernel
private theorem pass22 : checkChunk false qRev22 checkpoint23 checkpoint22 = true := by decide +kernel
private theorem pass21 : checkChunk false qRev21 checkpoint22 checkpoint21 = true := by decide +kernel
private theorem pass20 : checkChunk false qRev20 checkpoint21 checkpoint20 = true := by decide +kernel
private theorem pass19 : checkChunk false qRev19 checkpoint20 checkpoint19 = true := by decide +kernel
private theorem pass18 : checkChunk false qRev18 checkpoint19 checkpoint18 = true := by decide +kernel
private theorem pass17 : checkChunk false qRev17 checkpoint18 checkpoint17 = true := by decide +kernel
private theorem pass16 : checkChunk false qRev16 checkpoint17 checkpoint16 = true := by decide +kernel
private theorem pass15 : checkChunk false qRev15 checkpoint16 checkpoint15 = true := by decide +kernel
private theorem pass14 : checkChunk false qRev14 checkpoint15 checkpoint14 = true := by decide +kernel
private theorem pass13 : checkChunk false qRev13 checkpoint14 checkpoint13 = true := by decide +kernel
private theorem pass12 : checkChunk false qRev12 checkpoint13 checkpoint12 = true := by decide +kernel
private theorem pass11 : checkChunk false qRev11 checkpoint12 checkpoint11 = true := by decide +kernel
private theorem pass10 : checkChunk false qRev10 checkpoint11 checkpoint10 = true := by decide +kernel
private theorem pass9 : checkChunk false qRev9 checkpoint10 checkpoint9 = true := by decide +kernel
private theorem pass8 : checkChunk false qRev8 checkpoint9 checkpoint8 = true := by decide +kernel
private theorem pass7 : checkChunk false qRev7 checkpoint8 checkpoint7 = true := by decide +kernel
private theorem pass6 : checkChunk false qRev6 checkpoint7 checkpoint6 = true := by decide +kernel
private theorem pass5 : checkChunk false qRev5 checkpoint6 checkpoint5 = true := by decide +kernel
private theorem pass4 : checkChunk false qRev4 checkpoint5 checkpoint4 = true := by decide +kernel
private theorem pass3 : checkChunk false qRev3 checkpoint4 checkpoint3 = true := by decide +kernel
private theorem pass2 : checkChunk false qRev2 checkpoint3 checkpoint2 = true := by decide +kernel
private theorem pass1 : checkChunk false qRev1 checkpoint2 checkpoint1 = true := by decide +kernel
private theorem pass0 : checkChunk false qRev0 checkpoint1 checkpoint0 = true := by decide +kernel

private theorem endpoint : a 1110 = 4 := by
  have h74 : inner 1110 (1110 - 1110) ∈ checkpoint74 := by
    exact List.mem_cons_self ..
  have h73 : inner 1110 (1110 - 1095) ∈ checkpoint73 :=
    checkChunk_false_spec 1095 15 qChunk73 qRev73 checkpoint74 checkpoint73 rfl rfl qStep73.1 pass73 1110 (by decide) h74
  have h72 : inner 1110 (1110 - 1080) ∈ checkpoint72 :=
    checkChunk_false_spec 1080 15 qChunk72 qRev72 checkpoint73 checkpoint72 rfl rfl qStep72.1 pass72 1110 (by decide) h73
  have h71 : inner 1110 (1110 - 1065) ∈ checkpoint71 :=
    checkChunk_false_spec 1065 15 qChunk71 qRev71 checkpoint72 checkpoint71 rfl rfl qStep71.1 pass71 1110 (by decide) h72
  have h70 : inner 1110 (1110 - 1050) ∈ checkpoint70 :=
    checkChunk_false_spec 1050 15 qChunk70 qRev70 checkpoint71 checkpoint70 rfl rfl qStep70.1 pass70 1110 (by decide) h71
  have h69 : inner 1110 (1110 - 1035) ∈ checkpoint69 :=
    checkChunk_false_spec 1035 15 qChunk69 qRev69 checkpoint70 checkpoint69 rfl rfl qStep69.1 pass69 1110 (by decide) h70
  have h68 : inner 1110 (1110 - 1020) ∈ checkpoint68 :=
    checkChunk_false_spec 1020 15 qChunk68 qRev68 checkpoint69 checkpoint68 rfl rfl qStep68.1 pass68 1110 (by decide) h69
  have h67 : inner 1110 (1110 - 1005) ∈ checkpoint67 :=
    checkChunk_false_spec 1005 15 qChunk67 qRev67 checkpoint68 checkpoint67 rfl rfl qStep67.1 pass67 1110 (by decide) h68
  have h66 : inner 1110 (1110 - 990) ∈ checkpoint66 :=
    checkChunk_false_spec 990 15 qChunk66 qRev66 checkpoint67 checkpoint66 rfl rfl qStep66.1 pass66 1110 (by decide) h67
  have h65 : inner 1110 (1110 - 975) ∈ checkpoint65 :=
    checkChunk_false_spec 975 15 qChunk65 qRev65 checkpoint66 checkpoint65 rfl rfl qStep65.1 pass65 1110 (by decide) h66
  have h64 : inner 1110 (1110 - 960) ∈ checkpoint64 :=
    checkChunk_false_spec 960 15 qChunk64 qRev64 checkpoint65 checkpoint64 rfl rfl qStep64.1 pass64 1110 (by decide) h65
  have h63 : inner 1110 (1110 - 945) ∈ checkpoint63 :=
    checkChunk_false_spec 945 15 qChunk63 qRev63 checkpoint64 checkpoint63 rfl rfl qStep63.1 pass63 1110 (by decide) h64
  have h62 : inner 1110 (1110 - 930) ∈ checkpoint62 :=
    checkChunk_false_spec 930 15 qChunk62 qRev62 checkpoint63 checkpoint62 rfl rfl qStep62.1 pass62 1110 (by decide) h63
  have h61 : inner 1110 (1110 - 915) ∈ checkpoint61 :=
    checkChunk_false_spec 915 15 qChunk61 qRev61 checkpoint62 checkpoint61 rfl rfl qStep61.1 pass61 1110 (by decide) h62
  have h60 : inner 1110 (1110 - 900) ∈ checkpoint60 :=
    checkChunk_false_spec 900 15 qChunk60 qRev60 checkpoint61 checkpoint60 rfl rfl qStep60.1 pass60 1110 (by decide) h61
  have h59 : inner 1110 (1110 - 885) ∈ checkpoint59 :=
    checkChunk_false_spec 885 15 qChunk59 qRev59 checkpoint60 checkpoint59 rfl rfl qStep59.1 pass59 1110 (by decide) h60
  have h58 : inner 1110 (1110 - 870) ∈ checkpoint58 :=
    checkChunk_false_spec 870 15 qChunk58 qRev58 checkpoint59 checkpoint58 rfl rfl qStep58.1 pass58 1110 (by decide) h59
  have h57 : inner 1110 (1110 - 855) ∈ checkpoint57 :=
    checkChunk_false_spec 855 15 qChunk57 qRev57 checkpoint58 checkpoint57 rfl rfl qStep57.1 pass57 1110 (by decide) h58
  have h56 : inner 1110 (1110 - 840) ∈ checkpoint56 :=
    checkChunk_false_spec 840 15 qChunk56 qRev56 checkpoint57 checkpoint56 rfl rfl qStep56.1 pass56 1110 (by decide) h57
  have h55 : inner 1110 (1110 - 825) ∈ checkpoint55 :=
    checkChunk_false_spec 825 15 qChunk55 qRev55 checkpoint56 checkpoint55 rfl rfl qStep55.1 pass55 1110 (by decide) h56
  have h54 : inner 1110 (1110 - 810) ∈ checkpoint54 :=
    checkChunk_false_spec 810 15 qChunk54 qRev54 checkpoint55 checkpoint54 rfl rfl qStep54.1 pass54 1110 (by decide) h55
  have h53 : inner 1110 (1110 - 795) ∈ checkpoint53 :=
    checkChunk_false_spec 795 15 qChunk53 qRev53 checkpoint54 checkpoint53 rfl rfl qStep53.1 pass53 1110 (by decide) h54
  have h52 : inner 1110 (1110 - 780) ∈ checkpoint52 :=
    checkChunk_false_spec 780 15 qChunk52 qRev52 checkpoint53 checkpoint52 rfl rfl qStep52.1 pass52 1110 (by decide) h53
  have h51 : inner 1110 (1110 - 765) ∈ checkpoint51 :=
    checkChunk_false_spec 765 15 qChunk51 qRev51 checkpoint52 checkpoint51 rfl rfl qStep51.1 pass51 1110 (by decide) h52
  have h50 : inner 1110 (1110 - 750) ∈ checkpoint50 :=
    checkChunk_false_spec 750 15 qChunk50 qRev50 checkpoint51 checkpoint50 rfl rfl qStep50.1 pass50 1110 (by decide) h51
  have h49 : inner 1110 (1110 - 735) ∈ checkpoint49 :=
    checkChunk_false_spec 735 15 qChunk49 qRev49 checkpoint50 checkpoint49 rfl rfl qStep49.1 pass49 1110 (by decide) h50
  have h48 : inner 1110 (1110 - 720) ∈ checkpoint48 :=
    checkChunk_false_spec 720 15 qChunk48 qRev48 checkpoint49 checkpoint48 rfl rfl qStep48.1 pass48 1110 (by decide) h49
  have h47 : inner 1110 (1110 - 705) ∈ checkpoint47 :=
    checkChunk_false_spec 705 15 qChunk47 qRev47 checkpoint48 checkpoint47 rfl rfl qStep47.1 pass47 1110 (by decide) h48
  have h46 : inner 1110 (1110 - 690) ∈ checkpoint46 :=
    checkChunk_false_spec 690 15 qChunk46 qRev46 checkpoint47 checkpoint46 rfl rfl qStep46.1 pass46 1110 (by decide) h47
  have h45 : inner 1110 (1110 - 675) ∈ checkpoint45 :=
    checkChunk_false_spec 675 15 qChunk45 qRev45 checkpoint46 checkpoint45 rfl rfl qStep45.1 pass45 1110 (by decide) h46
  have h44 : inner 1110 (1110 - 660) ∈ checkpoint44 :=
    checkChunk_false_spec 660 15 qChunk44 qRev44 checkpoint45 checkpoint44 rfl rfl qStep44.1 pass44 1110 (by decide) h45
  have h43 : inner 1110 (1110 - 645) ∈ checkpoint43 :=
    checkChunk_false_spec 645 15 qChunk43 qRev43 checkpoint44 checkpoint43 rfl rfl qStep43.1 pass43 1110 (by decide) h44
  have h42 : inner 1110 (1110 - 630) ∈ checkpoint42 :=
    checkChunk_false_spec 630 15 qChunk42 qRev42 checkpoint43 checkpoint42 rfl rfl qStep42.1 pass42 1110 (by decide) h43
  have h41 : inner 1110 (1110 - 615) ∈ checkpoint41 :=
    checkChunk_false_spec 615 15 qChunk41 qRev41 checkpoint42 checkpoint41 rfl rfl qStep41.1 pass41 1110 (by decide) h42
  have h40 : inner 1110 (1110 - 600) ∈ checkpoint40 :=
    checkChunk_false_spec 600 15 qChunk40 qRev40 checkpoint41 checkpoint40 rfl rfl qStep40.1 pass40 1110 (by decide) h41
  have h39 : inner 1110 (1110 - 585) ∈ checkpoint39 :=
    checkChunk_false_spec 585 15 qChunk39 qRev39 checkpoint40 checkpoint39 rfl rfl qStep39.1 pass39 1110 (by decide) h40
  have h38 : inner 1110 (1110 - 570) ∈ checkpoint38 :=
    checkChunk_false_spec 570 15 qChunk38 qRev38 checkpoint39 checkpoint38 rfl rfl qStep38.1 pass38 1110 (by decide) h39
  have h37 : inner 1110 (1110 - 555) ∈ checkpoint37 :=
    checkChunk_false_spec 555 15 qChunk37 qRev37 checkpoint38 checkpoint37 rfl rfl qStep37.1 pass37 1110 (by decide) h38
  have h36 : inner 1110 (1110 - 540) ∈ checkpoint36 :=
    checkChunk_false_spec 540 15 qChunk36 qRev36 checkpoint37 checkpoint36 rfl rfl qStep36.1 pass36 1110 (by decide) h37
  have h35 : inner 1110 (1110 - 525) ∈ checkpoint35 :=
    checkChunk_false_spec 525 15 qChunk35 qRev35 checkpoint36 checkpoint35 rfl rfl qStep35.1 pass35 1110 (by decide) h36
  have h34 : inner 1110 (1110 - 510) ∈ checkpoint34 :=
    checkChunk_false_spec 510 15 qChunk34 qRev34 checkpoint35 checkpoint34 rfl rfl qStep34.1 pass34 1110 (by decide) h35
  have h33 : inner 1110 (1110 - 495) ∈ checkpoint33 :=
    checkChunk_false_spec 495 15 qChunk33 qRev33 checkpoint34 checkpoint33 rfl rfl qStep33.1 pass33 1110 (by decide) h34
  have h32 : inner 1110 (1110 - 480) ∈ checkpoint32 :=
    checkChunk_false_spec 480 15 qChunk32 qRev32 checkpoint33 checkpoint32 rfl rfl qStep32.1 pass32 1110 (by decide) h33
  have h31 : inner 1110 (1110 - 465) ∈ checkpoint31 :=
    checkChunk_false_spec 465 15 qChunk31 qRev31 checkpoint32 checkpoint31 rfl rfl qStep31.1 pass31 1110 (by decide) h32
  have h30 : inner 1110 (1110 - 450) ∈ checkpoint30 :=
    checkChunk_false_spec 450 15 qChunk30 qRev30 checkpoint31 checkpoint30 rfl rfl qStep30.1 pass30 1110 (by decide) h31
  have h29 : inner 1110 (1110 - 435) ∈ checkpoint29 :=
    checkChunk_false_spec 435 15 qChunk29 qRev29 checkpoint30 checkpoint29 rfl rfl qStep29.1 pass29 1110 (by decide) h30
  have h28 : inner 1110 (1110 - 420) ∈ checkpoint28 :=
    checkChunk_false_spec 420 15 qChunk28 qRev28 checkpoint29 checkpoint28 rfl rfl qStep28.1 pass28 1110 (by decide) h29
  have h27 : inner 1110 (1110 - 405) ∈ checkpoint27 :=
    checkChunk_false_spec 405 15 qChunk27 qRev27 checkpoint28 checkpoint27 rfl rfl qStep27.1 pass27 1110 (by decide) h28
  have h26 : inner 1110 (1110 - 390) ∈ checkpoint26 :=
    checkChunk_false_spec 390 15 qChunk26 qRev26 checkpoint27 checkpoint26 rfl rfl qStep26.1 pass26 1110 (by decide) h27
  have h25 : inner 1110 (1110 - 375) ∈ checkpoint25 :=
    checkChunk_false_spec 375 15 qChunk25 qRev25 checkpoint26 checkpoint25 rfl rfl qStep25.1 pass25 1110 (by decide) h26
  have h24 : inner 1110 (1110 - 360) ∈ checkpoint24 :=
    checkChunk_false_spec 360 15 qChunk24 qRev24 checkpoint25 checkpoint24 rfl rfl qStep24.1 pass24 1110 (by decide) h25
  have h23 : inner 1110 (1110 - 345) ∈ checkpoint23 :=
    checkChunk_false_spec 345 15 qChunk23 qRev23 checkpoint24 checkpoint23 rfl rfl qStep23.1 pass23 1110 (by decide) h24
  have h22 : inner 1110 (1110 - 330) ∈ checkpoint22 :=
    checkChunk_false_spec 330 15 qChunk22 qRev22 checkpoint23 checkpoint22 rfl rfl qStep22.1 pass22 1110 (by decide) h23
  have h21 : inner 1110 (1110 - 315) ∈ checkpoint21 :=
    checkChunk_false_spec 315 15 qChunk21 qRev21 checkpoint22 checkpoint21 rfl rfl qStep21.1 pass21 1110 (by decide) h22
  have h20 : inner 1110 (1110 - 300) ∈ checkpoint20 :=
    checkChunk_false_spec 300 15 qChunk20 qRev20 checkpoint21 checkpoint20 rfl rfl qStep20.1 pass20 1110 (by decide) h21
  have h19 : inner 1110 (1110 - 285) ∈ checkpoint19 :=
    checkChunk_false_spec 285 15 qChunk19 qRev19 checkpoint20 checkpoint19 rfl rfl qStep19.1 pass19 1110 (by decide) h20
  have h18 : inner 1110 (1110 - 270) ∈ checkpoint18 :=
    checkChunk_false_spec 270 15 qChunk18 qRev18 checkpoint19 checkpoint18 rfl rfl qStep18.1 pass18 1110 (by decide) h19
  have h17 : inner 1110 (1110 - 255) ∈ checkpoint17 :=
    checkChunk_false_spec 255 15 qChunk17 qRev17 checkpoint18 checkpoint17 rfl rfl qStep17.1 pass17 1110 (by decide) h18
  have h16 : inner 1110 (1110 - 240) ∈ checkpoint16 :=
    checkChunk_false_spec 240 15 qChunk16 qRev16 checkpoint17 checkpoint16 rfl rfl qStep16.1 pass16 1110 (by decide) h17
  have h15 : inner 1110 (1110 - 225) ∈ checkpoint15 :=
    checkChunk_false_spec 225 15 qChunk15 qRev15 checkpoint16 checkpoint15 rfl rfl qStep15.1 pass15 1110 (by decide) h16
  have h14 : inner 1110 (1110 - 210) ∈ checkpoint14 :=
    checkChunk_false_spec 210 15 qChunk14 qRev14 checkpoint15 checkpoint14 rfl rfl qStep14.1 pass14 1110 (by decide) h15
  have h13 : inner 1110 (1110 - 195) ∈ checkpoint13 :=
    checkChunk_false_spec 195 15 qChunk13 qRev13 checkpoint14 checkpoint13 rfl rfl qStep13.1 pass13 1110 (by decide) h14
  have h12 : inner 1110 (1110 - 180) ∈ checkpoint12 :=
    checkChunk_false_spec 180 15 qChunk12 qRev12 checkpoint13 checkpoint12 rfl rfl qStep12.1 pass12 1110 (by decide) h13
  have h11 : inner 1110 (1110 - 165) ∈ checkpoint11 :=
    checkChunk_false_spec 165 15 qChunk11 qRev11 checkpoint12 checkpoint11 rfl rfl qStep11.1 pass11 1110 (by decide) h12
  have h10 : inner 1110 (1110 - 150) ∈ checkpoint10 :=
    checkChunk_false_spec 150 15 qChunk10 qRev10 checkpoint11 checkpoint10 rfl rfl qStep10.1 pass10 1110 (by decide) h11
  have h9 : inner 1110 (1110 - 135) ∈ checkpoint9 :=
    checkChunk_false_spec 135 15 qChunk9 qRev9 checkpoint10 checkpoint9 rfl rfl qStep9.1 pass9 1110 (by decide) h10
  have h8 : inner 1110 (1110 - 120) ∈ checkpoint8 :=
    checkChunk_false_spec 120 15 qChunk8 qRev8 checkpoint9 checkpoint8 rfl rfl qStep8.1 pass8 1110 (by decide) h9
  have h7 : inner 1110 (1110 - 105) ∈ checkpoint7 :=
    checkChunk_false_spec 105 15 qChunk7 qRev7 checkpoint8 checkpoint7 rfl rfl qStep7.1 pass7 1110 (by decide) h8
  have h6 : inner 1110 (1110 - 90) ∈ checkpoint6 :=
    checkChunk_false_spec 90 15 qChunk6 qRev6 checkpoint7 checkpoint6 rfl rfl qStep6.1 pass6 1110 (by decide) h7
  have h5 : inner 1110 (1110 - 75) ∈ checkpoint5 :=
    checkChunk_false_spec 75 15 qChunk5 qRev5 checkpoint6 checkpoint5 rfl rfl qStep5.1 pass5 1110 (by decide) h6
  have h4 : inner 1110 (1110 - 60) ∈ checkpoint4 :=
    checkChunk_false_spec 60 15 qChunk4 qRev4 checkpoint5 checkpoint4 rfl rfl qStep4.1 pass4 1110 (by decide) h5
  have h3 : inner 1110 (1110 - 45) ∈ checkpoint3 :=
    checkChunk_false_spec 45 15 qChunk3 qRev3 checkpoint4 checkpoint3 rfl rfl qStep3.1 pass3 1110 (by decide) h4
  have h2 : inner 1110 (1110 - 30) ∈ checkpoint2 :=
    checkChunk_false_spec 30 15 qChunk2 qRev2 checkpoint3 checkpoint2 rfl rfl qStep2.1 pass2 1110 (by decide) h3
  have h1 : inner 1110 (1110 - 15) ∈ checkpoint1 :=
    checkChunk_false_spec 15 15 qChunk1 qRev1 checkpoint2 checkpoint1 rfl rfl qStep1.1 pass1 1110 (by decide) h2
  have h0 : inner 1110 (1110 - 0) ∈ checkpoint0 :=
    checkChunk_false_spec 0 15 qChunk0 qRev0 checkpoint1 checkpoint0 rfl rfl qStep0.1 pass0 1110 (by decide) h1

  exact List.mem_singleton.mp h0

end OMA.P_oeis_a380414_H2

theorem OMA.solution : OMA.R_oeis_a380414_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  exact OMA.P_oeis_a380414_H2.endpoint
