import OMAReductions.R_oeis_a380414_R2_H3_R1_H4_R1

-- Prime power and totient verification adapted from the sibling proof oeis-a380414.R2.H2.
namespace FoldJ2
private def getJ (s i : ℕ) : ℕ := (s / 262144^i) % 262144

private def InJ (s x : ℕ) : Prop := ∃ i, getJ s i = x + 1

private def Link (xs : List ℕ) (s d : ℕ) : Prop :=
  ∀ x, InJ s x → InJ d (xs.foldr (fun i y => (i+y).totient) x)

private def pp1378 : List ℕ := [10903,10909,10937]
private def pp1381 : List ℕ := [10939,10949,10957]
private def pp1384 : List ℕ := [10973,10979,10987]
private def pp1387 : List ℕ := [10993,11003,11027]
private def pp1390 : List ℕ := [11047,11057]
private def pp1392 : List ℕ := [11059,11069]
private def pp1394 : List ℕ := [11071,11083]
private def pp1396 : List ℕ := [11087,11093]
private def pp1398 : List ℕ := [11113,11117]
private def pp1400 : List ℕ := [11119,11131]
private def pp1402 : List ℕ := [11149,11159]
private def pp1404 : List ℕ := [11161,11171]
private def pp1406 : List ℕ := [11173,11177]
private def pp1408 : List ℕ := [11197,11213]
private def pp1410 : List ℕ := [11239,11243]
private def pp1412 : List ℕ := [11251,11257]
private def pp1414 : List ℕ := [11261]
private def pp1415 : List ℕ := [11273]
private def pp1416 : List ℕ := [11279]
private def pp1417 : List ℕ := [11287]
private def pp1418 : List ℕ := [11299]
private def pp1419 : List ℕ := [11311]
private def pp1420 : List ℕ := [11317]
private def pp1421 : List ℕ := [11321]
private def pp1422 : List ℕ := [11329]
private def pp1423 : List ℕ := [11351]
private def pp1424 : List ℕ := [11353]
private def pp1425 : List ℕ := [11369]
private def pp1426 : List ℕ := [11383]
private def pp1427 : List ℕ := [11393]
private def pp1428 : List ℕ := [11399]
private def pp1429 : List ℕ := [11411]
private def pp1430 : List ℕ := [11423]
private def pp1431 : List ℕ := [11437]
private def pp1432 : List ℕ := [11443]
private def pp1433 : List ℕ := [11447]
private def pp1434 : List ℕ := [11449]
private def pp1435 : List ℕ := [11467]
private def pp1436 : List ℕ := [11471]
private def pp1437 : List ℕ := [11483]
private def pp1438 : List ℕ := [11489]
private def pp1439 : List ℕ := [11491]
private def img1378 : ℕ := 68815541543996706773274216399951286711829952247649432214047303720612107618056552388115295750318448057556667530392257306187323274085507654851780078511431719936760354350559323621199596106252294621780560330822821671123035086760895157556731557547019877283840861245238282803237940136574996395751784789709260207762001086106184701047160307067280071878620239803556186139879294891638724892311539926644101633972736038443947896082387989185
private def img1440 : ℕ := 1407131068768919750838805598946125397949984252381355909440131904193092258523812281052901555953651207499101560640633139024049496553104549893835160677093151775392491327576171134356027188482535940861735678674287779226376710805431235592141504192356353974769973930299620315659941142374948640830718159365301034006374643492722047136868841419992441967703394440626073070035082592115545329710446898278925826100812137308961482933398623023411671570838638050058811643739308764517154412655907283796250720501617266402828510671237673039669805292702552708286228615557143784529560397111915182033051797459352329016820257255119261524141398538278016760957119879787105391876387967150496919683343351719534455296141640103889507860069187322429864841928160766291376404985688486864807067066036074596209959183849493741823875549176186653374245693937969067595652270900637768853675647540670972316528050933166504707944787122903905512553124882215857348280872339746058921935510147531114019365735898022238356075899594547812683057705404039899221953893051830065266841478032042796922049290954247354718360691097810561119049842711035423818479872297267548178454518737835555865237024988497121642699770853862071539779493517788377845019238096523401657550924671403363545874306084641389259645600582557623434356845267473773240259956151136678594786979274319697
private def qsJ107 := pp1378 ++ pp1381
private def qsJ108 := pp1384 ++ pp1387
private def qsJ109 := pp1390 ++ pp1392
private def qsJ110 := pp1394 ++ pp1396
private def qsJ111 := pp1398 ++ pp1400
private def qsJ112 := pp1402 ++ pp1404
private def qsJ113 := pp1406 ++ pp1408
private def qsJ114 := pp1410 ++ pp1412
private def qsJ115 := pp1414 ++ pp1415
private def qsJ116 := pp1416 ++ pp1417
private def qsJ117 := pp1418 ++ pp1419
private def qsJ118 := pp1420 ++ pp1421
private def qsJ119 := pp1422 ++ pp1423
private def qsJ120 := pp1424 ++ pp1425
private def qsJ121 := pp1426 ++ pp1427
private def qsJ122 := pp1428 ++ pp1429
private def qsJ123 := pp1430 ++ pp1431
private def qsJ124 := pp1432 ++ pp1433
private def qsJ125 := pp1434 ++ pp1435
private def qsJ126 := pp1436 ++ pp1437
private def qsJ127 := pp1438 ++ pp1439
private def qsJ128 := qsJ107 ++ qsJ108
private def qsJ129 := qsJ109 ++ qsJ110
private def qsJ130 := qsJ111 ++ qsJ112
private def qsJ131 := qsJ113 ++ qsJ114
private def qsJ132 := qsJ115 ++ qsJ116
private def qsJ133 := qsJ117 ++ qsJ118
private def qsJ134 := qsJ119 ++ qsJ120
private def qsJ135 := qsJ121 ++ qsJ122
private def qsJ136 := qsJ123 ++ qsJ124
private def qsJ137 := qsJ125 ++ qsJ126
private def qsJ138 := qsJ128 ++ qsJ129
private def qsJ139 := qsJ130 ++ qsJ131
private def qsJ140 := qsJ132 ++ qsJ133
private def qsJ141 := qsJ134 ++ qsJ135
private def qsJ142 := qsJ136 ++ qsJ137
private def qsJ143 := qsJ138 ++ qsJ139
private def qsJ144 := qsJ140 ++ qsJ141
private def qsJ145 := qsJ142 ++ qsJ127
private def qsJ146 := qsJ143 ++ qsJ144
private def qsJ147 := qsJ146 ++ qsJ145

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

private def img1381 : ℕ := 1059561800554066113567313834012308992643719831907964714194767577470976497574612202820736286673307823667194626900473782232497992087858164349719594295310362561989771651004660992163187892109855735231126305581227193116804279476114588007536655124465806738042422340164415130996534130155352314444414406940387544079422446272230443621794960131908604138778065632270662555623470174742609062087077355448787667470060412401063098278993224700265894474210896033
private def img1384 : ℕ := 342930429536475716943247610285966496136230882640324026575109445611565831828195873056397364388490810207977253187403802985643573641933071851854725866185464961044234037836824196411171656367183243024930344711208597934943747176141606564265694437662536898752474763342054981866255708807266190971770857537847946582338813177902280499348533412169140978695767270141417156292519502674509452194669734343985595899286998296227198564725686275684116162216664601226241
private def img1387 : ℕ := 95202233173455886183735630052551004802435098081244113252904463073771985191773881216370854266836884050478343664875368658430285230517985474987266197419703845407198840350002258800655461943526019041436608167146591451094681985189570908608271655808003511231375319859711368241601535806921317750905474489571757679659023454578404713879400628143422433135630082114404976922913259640421445233182892730000900322879202974973683566317481894828828228623589953318021256769
private def img1390 : ℕ := 23042214463759116110839694324256552911510885843728925719303225407286268754182099874741557865258187733205233793540538864773558386541560262630915388163969889850680592851805982061671343700787377344538023947809632205584919851116530523885007961102416101337347605278125698903963922672643123616164748583825011136755078165439054019413013197887572993224955533386011669816738744501393516786790169558428216601449112344779004826240700318719425940318140057021270807686702353
private def img1392 : ℕ := 114305053874396111645556094485678540269271601267627534124282116191896754721178393899868313085965769511383114000538391008692977139842737763694319804485567922671918583164552715728925633801874123794037234065837383471433873753197678363653871137807061141651558055139551120740078731123821174877235688996480274593509593701245487357420888096498621869461229462655940553873285226160765731260861082206387274422087251636427549637284718383312631211393961311694248830845688361943655335934948571017
private def img1394 : ℕ := 7636795542365334600144579171509228551482595805381697150456645562837619665480808629833438232082754162411759598755633504431487182849986456342948208643893676122891875568382091129302473520515451243574617160032580861664427584706686373452399409038689968134711678027743056914044297871851332834584232330057598098850391278601689352714457029691676013931051351777222858082335595011666848289924030950979630114364248599788362600569906709777467995520998762575159452988352366431885377045092654552244015096193
private def img1396 : ℕ := 475348028563159076129407720846011726165338360898201145878986066397178275221804356680526101030980869771587630149506715260476890947814187263203157038202852818188075723400328754176854580582508229193397315947261532429256084160411791464294249288169677360794314330365569614324483451578485452868054154359584595097678705965660558340436944474491521461074980536335218747996601819780254125882601914755079665811158113449295177876667615771845689846376092683262927350180898610771184054161151500244295004073668085323385
private def img1398 : ℕ := 3233160142223911378161201543308212270121658592663704594538489999445343007522001829947396734141712453803150842115132107843755408824397792703305953490491222191228800042816183299605682971398481587262770513272280601610521478121407215340533295201835347988930674876469576374919945050322617106008732260168214456051520069149885082442647589682793390139406772959805636742209937361925391020823954424181789955163298464099708292541849509634116086191430042059472701474907364990152482742654449440898538791897702488173526199915604797995719189954138624702798379687903105
private def img1400 : ℕ := 2979521938581473075872679647921700273206235559854815663364836855679268243961134181624844362109123363769031793349707178315814121688356436488039017377112379239565800037288558553263586637354324812811146362538659221511826159932571757212957347716294892370304289344977667169707958816335388564456224191723276170924370782134695710754899357414515608046565833640890223149757353518103173863351881390170172225389952139970015952173313566613965353800157692704770110817199900057770160176360418561386537879871129761190524812683650325332444724760500666193092338520470089
private def img1402 : ℕ := 187913289045244699508057247192453658391221209086376516801778880867288228388968152900282553602212563592591123546090239320406263803817987879953432646721702581749760542660018036349375122081764566883778569536484457735588530993228675554245076034250599708782078875506623015722473080555383499487089065408697701185462444406532937073720621859114203166875237361176877278925602187872567476833298892697640573210125250503161511030342285631657223043436204894611699731463675386632528228150299970498294850471122573154291232066587212158738875249518978009651471911120088745063516553
private def img1404 : ℕ := 12902335664970937096108858586839163321383890222853159444411374878642718504507367975452856648465817015010190256762956451828157021214830562133739741137873354360835725953983561186530197037305677856508073090440766689296000214968063008360972520991914151666210496770420808410114219243442538327024412517449152421926632267362195615524014843477684384351473589940955325828959006020028544591212004645312800393242078054311582429328506532238594939979915870993101119538499097234885133026122158568807930620656817145795643137288703914441027036893998279024498080149589677591989694840202105409
private def img1406 : ℕ := 3759558488784103896858977325203324915720373007339731217052185377535248634307356145951876727356506466100060841266216285280113497875647780118399764622315032982791052429839187698987766487994567672678544208220752812758303088261263254465672551665068933819888359670414547607980639213636656998381695865475573698574897127905171642503860730553205903085607843055210959077520271418448646907647544180421947236666076300264370108624109097752913899696873648215775072234659221415108430282225675256765020305391383467462178996381183921489339602563324961623976155815169244311577424682562130775673297
private def img1408 : ℕ := 19241170338852246762720691291078171798870518209024869617632509765564961556577315781143978865037274412796705902953618728266445537011897762658348564404625244303303004399627497156126957770398889424075655082373540844307501238333775883556193775737762283075965183332989023470569737552417814111568440938815149102562944538207154401041011697495170003838779133522913049425999176307295659410635165771790717678435469206405089064566753493151778742091798130290742946030035534163286776781828569018916910227665054433458539132907085397273745258685603280950682691253958041906525938499828904161802883736458985183713200353
private def img1410 : ℕ := 5771953811697512435739004146919268825532110787311682490712609617307784298783029125407992687555876926300130632893646973022638822479755733150791484766490045552245634270048440338224367624199661262002647410034179661788145749570847424955853244329549002059605376026544768436270081264238464737940854400486189968214973003184652357530243773078017707014522877634665276061936358198724876173618031699529214274956482820372008062018513292982316948857759873421293429075644239234965443519019422705144764096379778482762936257592384450527938166951615047826131710580353361080839546976415018772053812263718723198980183750335007863761316367277679960159033
private def img1412 : ℕ := 90113579301647341866423112453029648556614771846679715242923986658781628439636712854714348675673757217177226022437812365343032153279233933270604118218876214287521863182834887569482398822103219701376373788703104803683779156509993985645125336211531158509764126140253313564000109488175020420932480562678373427598170650070728320681317528391856962599797221019561620679073626021921884467492655893817763248299287133996340898270741701806890426864958203924129121236178185499128076362571725464313746775703871903283027963393190116221223704859787466200937585299744608570851040633032601726410376697628613887715681183495651780824292364494492249035953626058974340953
private def img1414 : ℕ := 619570103514012349063330218173666153584315690248929920881929686712632238432661689626955444146077469418893544650946831370199894853923629381706178009838182460289372226358345991580958499856649384586424853978837160228217077696044702917591179494204044135882653438022153147516681473734395564063972139542733503601274743935402214581485400247631485510517128414494418047425011515649480754532624493365404105970640463649497485509724789292413419473711600583811583816291745585591834828892771605897710368006521903770957805446575307343169825853315862006861301955511263401401188874233501731600623002137237113640531826602576609666804080916501368007308885745507776274462796537393543000472470688315952288627000095305137
private def img1415 : ℕ := 3399572273996918281127813101444940985874710801215830823805693905200330831654743342027864453301823356062179689797930181005338665170716566173502848987576364260478251796257662182770950085385296929009962875275848337872420323575871021330597026852585232649659968549882506575823806170345840316080134892921800489197348758516202103947947810521623561191072227029767393327639989506680967974695247729709320683952009842164868544899684141820083940183290213376799932279248811463403249867832741877625660108537416636134733315982702134921615313813747466694884637328861591135044416707711124477793784292768182480546742414397253775884742319423665410081173935435942926949248254460045267532679813094966975941055755744540385026503760687168527313
private def img1416 : ℕ := 3961879123551470554805490649688277875203613934088382936839452430157507831691656542790406356836451971559151068636335121243648431003085354082398666534445580224521981009091204670421812180688239672761834674742977623592610683069729183799022084694617185683915869580633765340478130929147673592851556057639215390349904896345243229789713450758698937047068752885055773375061640976189857094129301764513346110580612813349547785136342439475719556904633004320201705245925313318714568064104768577125082240633049984865517666406136284685889838302516769227520634450419543747334933885083041150724427163906738115178781148152483072285582033985059665862014442004354406677110077197905853083157163139101139931946297604567376350510523372167238932322006858413511073859931765
private def img1417 : ℕ := 18397045729182411874133310549976890239558020247703025846734981815010226921332909370394068814528947732402186131915421303048388395812097156037703720902971593349089101991289020627673995118803800531727211441738476659406426215255757851915255222032426983237215111013829562391612993667957814345035670853689324474275270194354290373362887598482153615544823696377855553243444218681992800065513233442112038473240333465348690969623766271905996570729714956584166794889080684607616932406449301460626275528314289785817754703264775476779334915019059279999240505792136567509484236405383685993020067967083325773966601114868911404002640498414322887433335842478683361788177951811648350370447729230286455149708531061938387406242676744466687068729649193681596422612529635040744167128288241809
private def img1418 : ℕ := 83460671847813112292059377627812953311018145853208237987696877158518623107026837043144113981568456201961038478928375860757926598800795268679159129022742365147982709279332052316699387651316712653688184993849524100739193961690672464043693256642618883222382902327207918467878108326149485367646221610835431857813540210221631501731645334138256206450433590615376398774518749034413643802548603709461888553551426459913690811447762860236437145423137699290779786861962072629577288969088811291145405411896388003499333351613197138427680275624802918567922860606651072300183767640787832257961370410759186721163266670596597910514704758954647166000012653311991748363845247323719398399512343219797194513689173777730909851914668561021106378464611915552653282404907671203404346125541434868630789242465030542465
private def img1419 : ℕ := 5665775571741100927710305313529689770004295154481099442856446722170698565237974233375870597044805747568478320264484927743922125762824966650994762621848725485491959959365540236131433087069892192623707398509119055661833613317908635313094739491600276157391599941877647943124607372292038414590681395490312917030308501012513546240485489944835360917735431127760095196250966842553101509643947807155828068214383906069604578125275392562329431057479900399509155736872959756570146655887076238333161769813805358887881790823773919407447133755892727382827861416169956581284572416330184779993620884582309427958251600921006532286385438398414490103085564040374670388177885986631637998958090289680699019559447986987034913977006396333049692882281174413540545662459623141898820424680079530042590492256135705945097841699553
private def img1420 : ℕ := 1501384484149935366721718352579216446719818424143324034890886557660525882271261809949996133900344495741768925083485860711329836578256987296195164989168323092652703031489693846629263755636219356192915654457161272459973637552543279296961668559558885185433222929223777136685966907420389817842986123476888320510614679277925733904692292191788743547054394572971925802944887366019973215721769886041094014047312731100025267072532219503944217340083411386619584392409395541044385609128039443601778213042392933482192203091976321425818131117762152512222246286054361492327083359746639317313342036293163477521985700294010115047661530639902654944204953366107547879072395431454505853085891458090173529166004612070535590330548574801345099051940504918212487776743796433530994817371193130713858328315998078418074288398184772289
private def img1421 : ℕ := 25255019100462507282695396204392836410221586628569104270708830431301905255755885729332487832601130647947543944811335731876786802455082676094164625692902084942638292482579845285042563899884452822629546509719637380141566068243605671226365751268142986098229079647604152542312021905512128198780136039276363403325076974639972719772178252594465448113451949833353572737887486366647032004042051443906602937006260369676693722792106139188092697626951901474959233912849305494864512299788653836596779004697939184634163977865846314833595040171348073977200337025345355834523926831687228807366173160459646641067763080453492061394384077435860642936518676045887604418778563346532424251564656190144282845791243773752752222911261821911293406197011564962007108592843956921326805233006448216219694275276433304481865983171090498584806735994981089
private def img1422 : ℕ := 34293381152991455209191350456663034219039453660608212225294326806502615289303238443684008827777926904127965086207206367939331112432367835835939718753735358449971865420201098674555630105898056019140800499601870343072418242482599424202439378649819634418325065572934785014966645872106469020711771833455696721666936910410737219559449355414056078220050865279187205789259937347298062174095406418609661850541835173124824284699472797128220220799272662143819348017806639294988838326827898582261145753998052266112995247902753723512703100076543962772132327440081922954840719572584852744402222133173177152214038168504544700718150467338956081284416775901561685619824642269937886525282976380771022002737351730374590838110410205570248638251818768281459879282653537441287299915158395731234620608167040844822242588353808878896560457532477229078142613217594919610509905
private def img1423 : ℕ := 179632721573901675715261811127279382485150860369157519330044961138966054683966551775383509834820033578613375957776496689495653778358318232239342239965094040757886206160228556159031958639811624390694411495875829514361373846896907425687780480507084746114872730387561429873344293317307285660624527817563239240151185564193779947459908800806158243698278210759409812953392726162012214669538356188878420345538264522281691115051639545049674855709837345633444086686965284644020184221060981403198799143220147326792025987704161048574247496753502210800070636736823682615212688007966034432136253756390567681427916518070972837162170944939438193758950017387019847990138399072344532900600524718819459234814118929629892975838134769627302366057972523541200766164947284348632558561248690831695015879384260452051306286591082576741684641087645591942175718929222289431636760423318753603548903745
private def img1424 : ℕ := 44335888424203821762482132885650171777810625191106587242559963764898157844091222929492374368017072845355221239580728411357463282262962037210606037646307464943180169009355852333645457367802779103043208060044245762908561192569753512345920140455815800766857420689697264364532991218899440288746588967948072656295207949915128878688816336250468462681421481550284444014298296746459358180776811349629487165132203447145406634441267076604431930678145289096512250951463334687326512160916497873292166026760015242068757597454234187811155415664428048847981217237571403470740276503420057092500603157610765034841935015170543031698972965938898247120313424071919047345040305017757103495109083128929651055658880450425024746579472022450083671405858371921688601602575306622627435995477266844661328315467400818453373195728653371742469244910918073706498827573388399314783738624442516480783275207710273
private def img1425 : ℕ := 198426141250389534086305891941842245699769036176018826946964522564466232731200660776887784547378199044182469215780829003839892568040739910804770908067847774567826370686336764128423021689111215627622918194272184463950679437615681321232499073452420462429986657216148568757564516733442567808593808301934796271395878906903816734495818377703909303751037954896979606536790170087553469590811865313736328776013081354126250192899124813533046798751637950835185938228023878970434052891767965739170383312282022543327067052113574380943886802289224737800244125661171768215056262638830379513385449800729456594665180559609050331977448041380161657708810831498820369850446412450674089386314506416474330337196833877211945897702786201983483073556763422125497357002434707904894405595397416278706598416703515538548569311361342779559000322486791016844059271654712807394982056669100228000603715884297948630648724402135664097
private def img1426 : ℕ := 12913423733239560176056396877950440426161398540836596968985475365014628117203202699323029600116416511935970856415812252723764944414349108511890660642627112245184989342267083733554243912643968137519573955500057327908774422223938655398430465126879823508220235621486546834047197220386881050591123146651193157819613252571023837253826932852657323686304679179620408832959109895478110181356236051951894137318133688889566158855307305607179628745869658663834305053929547165675194255591615055815002759382809967804989194491013027377059988548143283500189148143038905781698537610522847731937171785083911678281158133367120015025062792115914281462917772729386816452201880535462098587361011945477592733397919392595019244124095281955212292277746363620367210313522614930334967962168410007853561880600395851929455648369983306094155126319032075754448690342241567945894279612188106769312566571382787186403152832005354636699900348641
private def img1427 : ℕ := 56749923480799499033367391371847887979205840287614328082065834697601085031691141413068699561836125675912105025654932256487269843475071004384174911557890400615474246570130132741153040620263578895469163109103496273018214077135583752497746210194497429903385651295570639693854696766752341336635234708984594863329726972474916974700562671192853131403442685449051543860511948911261875853727360482571922067120507616356020266530209327788007595562573914823136011073255519215147247469872761454745897214279521923326395654869944792336404169848562840775216729249856251342112074832784982011285484841881873894335524067517053109854581054379016017909890111164070397018364612327377592090357477439647186870921763705350590186621901977318427721756811487677199806787912426228521559347247557089047290457977557914179815534168278407392390090130693815971370255243894802363092348990663717211886993292904131420310270205823828175150115963399748621633254590808705
private def img1428 : ℕ := 254178943925980299206832000774896548880174352634332132881909222766172092037538684319456479470312133666620006701296250029596617675842910151522407923187028806110332225761312556157575796809211969255697441352259811189462816642377869834602903706957564890318744590052774108037725235450828200694777684939541478765253006897929712912713875828023474526469802993030687304998647798804527492503156461558262817084800250595794672613913898212846458144880011460755718134916416268754514174613078699010367758447573823700688361603356639595968869801729565496567935109413992213622389370106441524773634393731969731193740355259704620752779861569709277330483226787060944484372424705141280542513734397709356885798635739665053550627624134778201572430142336673371613120837711538120548202676204303046940926353703671014920632989163565892591415663432027405794038861607068101390315049474772211255162233687662453905692528218255692873475906534957247386429134080414909542812397032406548697
private def img1429 : ℕ := 89856801649700897291626334128407277454082966816202487723856479394441755765763045826873892698388821851420380640532144694046138253186670253238006924843881346688483141796516946673951543763721490544583256307395618533556324329203952611504693813223744366909632630518577916643025703673566845942046941453602764404051392610926740708408117072588631177154091849459026215613323403946646101430887417895339843650830209679235506514734898142361037935694870228307340407534928131400743138339972763465839222387250457625260678731776182033095176974566028420731255346434719737826493087882874811164347235963036918088115104501917679362001006010413797707703059698396359665562224038756062213326980730401673565299412919505002475218420718430437072655833235168659689276206463593561341307519856682574615533194025586110666373722348560039650255082061167682038550616406913659729841334082654994463652925869463674823133358616338170361276281278398128574990363743801298922209940298724188175284938072984544757350525814736353
private def img1430 : ℕ := 430557887107547855904179725835132910912136585895504155274479642272977512366191159062929382659711842923666379557902715938761396888220592728681665547140969073370482259762742833297188930006325715464324745499010408915401443335786177563387892054296439104990138622840758632545364245613970723465858514882225140122056305463074987318244649194518353456438027481332200052116011135396004142840569377800907627998628989385045998047346592615448781545359341510611949762202148540439937208136260893963203954974868439379731142376152326630995113918153364080098009612993168984308572949838424337723371908177633723802431057896038035928240905758978990554820907085393868665144241937728779214097418848835805918648668638218316246423724173472789905727462240440398682729472930519191186907428924140081030194419319054084719750493483486832863464529747220579214209880274222194539150802707267569120144251303953484627864826727726859038678842200331025027505012238876119269829800106864988774565495679448654362162750347022346811095450021829829233
private def img1431 : ℕ := 2492892441110517053926488434163787834034248919358172024886481179336526495744581991900634681557700113212107871277953208469454052821038168760883931920097362032147265232146973894150353630813206870506849315875768676533859684344019193993475750155990874282207689947793762308771880695015806170006076773185269338766352795967675759782641141120394920033808538045250759199238401738967143739699942814709696574975533513943670701488712574917826096745302398559675780379463039457879286929056615076776920146307803930691721205367470628416975265556280111296862945596621014909958095995620020210220837488991462864444750335002038990531265610773137769229170701147269276356417643298642281362360571618122636799599411333120964891194994604619185569130535739308030276414582212687711360636904008753927548025538903322977139512880977738941778075001511503449262961154433658883312744756104055091701093009562588533904329365759235210755150931592583452897240301797899811110718499015558634703854808224686163131443063833525815442680414575096754989221121038640935631809
private def img1432 : ℕ := 199709620675101565252504936418586951634970348704445883981676548909097130367751181228076532907284447106824041165018597580864789316394470977263080420809367880834270778895424393637885534656194722801580995975159904930203145288951787079502323850318903236634624793171552145980976604045717249345655973968786197475636610087765505738898181142046839814389030717054662331001660321300949276411426554644597827844507828785430025597072460365398125993649469416561747763408457826129420209745028684841154650856788342993208196224512223797184071868608082438431677269782803975172210091293016736093938309497837575885410493481089335056143661852202340545573436211647687621413250999852479614649657427731753189354377208808180738805671638656360756109422656435107080913308827770578876735847991163514511589280628981293283751337496969233340479517385216888700209558839501088602862866503754533186230138321542394626016440507812417312055224783088304487956434694716805909851920649927402168440082673088391703759543578698077814535712778876644483183152895830200721735547390465457059765559217632473466045057
private def img1433 : ℕ := 240783671338688816634009745051568057122032038962875787760702132977619495233552239072580269118081020324968732261660914380085816693051876137865339924194457431503981973048617281727273646884383865335088428248847082939866971044055785305468818311734190979261051129767531788695583438660123607599547000693283290010913954889364332019033243309103108372370319331981616812746497756342889395433911889580003163774861157437898188542721516704092867380228962838030806308219189717572890853529971146940752820700120268038511442271973438311743110351598759083254587107732406019944772958316219382237801628438420111985325813895377273940846841931368240518285396192760263895604161444211903712824859086759742327788531794890639926125502007336438165122168453103124646978061248469911404621997180642112265285959709107954459643495190000805979333164726186146182645093949914841502033979752808733894376078037028058345676836730103312695968023865142615705106123154823407801773207598845863178017189558088878848690221880577426791700906146454857212383571050259246145194619712924639525646492741103904070198767524955602332157150306271225
private def img1434 : ℕ := 5485685424424316580804489808025354659772876746790965732944879110223009278760551564328147398112555595808175275104173723882389552908582818013505259962233507320202009047863281195063793870668113527110874353511196879595979301779605924922434038733087196029825027047429441615631010472108052096728314832269938971926537930514016653708952434138865583623504573166293378066308954613889545533877046212965304138656161855067641369922514268336150441122352369571169821155012891970675946628541005978095965664409578632132315344302234153007249178695811379345648815127380094356132635626556065303434831838807460560036758674152384617450458589825838685012143886787929237805499430474890927205327794711118278457781837659190808491433404767949570487676119164294817042705961130977110282014501972569381271701292072486799655886073970115033163455547455885380880722767728683627725911632224813256015146548962435045536458745462620150140043552902469783277873287653760087096864037395792942633791757746969508051263732078410007124298537311584249243759675530798429546254149458148830776579816429696639856626098639825008384111309273566905964240458776080687214292465635535599466977
private def img1435 : ℕ := 26452500993331858690406578559344716902828965947347356983779020252537272239676986954817736973505057557772528908916976249967999794061381188931711216214978564339021813454524447018624303094716387569238416869281953600213435602783567075505259549999141363983809160681809636734177795369332716451169936044497724922854296677353958925763482109784424036253110550489712034958614815679827505818193065332593280651807364478913517767271645981925678289860756934573575968608953777054920836504537116762549160157181924491812259099276005560307869128409723729065125336921710902957765246446942295677804105706937202683433098866025311572931127256409265791534713834482931912693506146468597901650481135486019675739851058626522259556422183076136074189562398195832688232253992362757297204341326421159141206641980976089801857328220879419273945070921724388827063062727656904232043863029762164135208551175815883714305689556205729680367270066128976446181879205704764762133394098270247881485635925810477931825477657048476521647992985117572836306969686489370875751657259205881474833837911701931842207232433858271891630610108655255299752002805383191064201947650727056791426876167221705418270339129
private def img1436 : ℕ := 30746214493290966544877066340925172507300607562214205063683145909740731993926882378643940754228115810991766936534376105822014356907133413880943506565483388004187437832323192228826709968104977201988846928277350652393467191664424441250545670989253572706580987239774549353294828967955171993743028225769967608449214715932637937382644885461899418259921025910164347930418662619427574582182960333192948010227741242684916852697000539829284769643225545368597653894254312020064494509869193001984384702834501703364696512862272210119299409179037880985281869151133487680999460839115557734539173857915993279485382264058552419406409429882058521154107556556979650523328834965901868691378314783253351621806052148173527597342757326575755824690316524179764913038095572030014719635506545057140953395714514006955246184407102243946831283150608170011982639952440074631978164045446641403432368626046455544271907370963909252486208687466849287277974257545007800430562405907129964852660879267717556724934125511939245313915467843996381229019984089115467121334888572637363277226318833629640440509000429123616687399460708015522904687766655072717196188239507125256464090758077271341870876050104916634559019023901947533
private def img1437 : ℕ := 172046771159041905018801671038507246312363871405951057403506953079398118456256940004744790637945109344120924044145405997497916114703098698251836726753414725203800519770598785776155665172076925877515644996739938128148155398449545410002529771383604633383230364890225518471800329953551608798167313647532199927970948491925491716816431217549749408579525797456956890103594812388980937348751627431426880728576258297188255572477630232792425453519132118825357591042747878411124834199103703003321933111537112328862767909306405491042969661065808372331429875723977722957411204438348376520316436804726303904611325578882424054974840962582662539565422782787174579914706463605552228568130180260562351027436947654404653334738004536368457628792032128588987439666025843260191757092749891873851083985605971661638907570413076742482998507654953088726207530726252502605552068552471347751330349644031865743177831059382254749294938668625293731414112602120972217801580776627050938628358934300074320235911671266843228301311082736586201958939608415887684893974700213923122891703023166159646139181443009405503987551755815975279770367573873257024824827914925104378651118391410716615338930157254368043010146535076914600799983243476124073737
private def img1438 : ℕ := 66976350002750515482873540893797838474965843200917409231447493072811832255502262609981647835000553084548800393258407173966238468845980940465064611659882450966644117808934995503221306726280420506240266233579668047489167676380868275347344576028570661065937120952248355191508846448602776221289116205256798055035152055256652684061731940206928131438005143655605859027531286793763163662728587697183902939961803913699055611157327173165087413197613430202108394577971062371034083128606962980423698512693079376056423728617235093014249482039610037383031339701196298174024484805350496072573621647582499195422268196374941594597759188083363208271789813707743974174529943246145576532328654506488059603977371764028435205332559740029872452214570857981098340732219053634505351943732793383291584484825569900742171153107768043043203563577709411720505360648766830046732767986320525095996364235164572075765201917194109946600400300036196962355928777373013616798105452084346456464382882623284723996624533898119306836806277618790488142164212381949387848015194430417669787475679689734197752331178267133566481748477094066443904655393046618910969546609415998289401482475840007829887697475337940800558722789807354083168576214241568682706708228756932183982724131828595306813288700013767850617756881
private def img1439 : ℕ := 82819268945548109082465782901980538055489019924157353951824830314894230505809905510406712401244564455044685574613608705942239348918777251664231038352491571449616807238160930568997250433263356094891580527975899102199793124930553124639592751451690393080036396190447236820466690158682866425351080444904723363724170894305914625074759865116991789308566562585589077157937726073095180893368286752503293127752393461011033895852961587116003978187092826751031463975326879931463264254493457952613802443101609884151359334834174365471999213974007166278755106735726510283868890548846393515236112890397114402729755562616715417807359371688436053500853812647085328066550994709545189431834695816591993445998957753210694618876898513116816511330324388361360304679668865309586904515363496913021902893790268081126706168441990877780999696979495014513253503007132625675672269009434567133514137997423878812356375866825336435214978084855993418308008843776896782231906389498578906944939886846995048385910916386507244613917723980349271237566245532729489799684971928081014774798316153109877230163396872455906544682154742449637770481225336665025682974465253273486128239087016757204066130279165106407756215494852821888569383572132988245584516237460703471547015130777158539475442510532783924090974357231722495694427099391887025
private def tr1378 : List (ℕ × ℕ × ℕ) := [(82,16031875412431003564540567198698910400671905616424286292815625579562418869459316070310898895494335725807515303985549966840203646564643847514323919659010541642049712044753776490178086593554128886241999571846642138054208732682308672465664143802431316801585356261626749956405504523673111710467759938202836280248889839727462086912359996176746865358327001893858168486311657648670805535220096138839854894876374713436138977229227956112754145,86779033938439886040425792288577494400160191320209715955950571068241317775247406140917979501208313769440857088352283810569885195168826970522748546946771878810160835446412715488288201016331137909505),
   (80,16774376393966017278726050413598938672094313517632696048676988865096128767176895654634414312276722694435338602741597844537995294244993239838352331739302441903835787345687720028653524125869164648081809763140873082338593728389955550303027162053943905907737857314343927684934684524027962749273047763918886343113803575716274481101360274477344180639890848714995463873737049949206906645149699096650604625185796426958995587958865183223615809,1359995600987793572190489291967527671931365554066032369348827243703173758432182768778694657714259531620670980534501618814415016405460808134618595939707734155304660944629030084929428147927451140),
   (80,68815541543996706773274216399951286711829952247649432214047303720612107618056552388115295750318448057556667530392257306187323274085507654851780078511431719936760354350559323621199596106252294621780560330822821671123035086760895157556731557547019877283840861245238282803237940136574996395751784789709260207762001086106184701047160307067280071878620239803556186139879294891638724892311539926644101633972736038443947896082387989185,1394106746773093188260866700915422144936173286489181141035440147578882502303504077079441457913498427369162313597166914890639753661429110312702745890152099057766591172383261999747603058714280960)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1378 : Link pp1378 img1381 img1378 :=
  link_of_trace tr1378 (by decide +kernel)

private def tr1381 : List (ℕ × ℕ × ℕ) := [(83,365835233541501747925063318166639938308879763688038721172349138460541411999442490747634602980675517800225144708872054000346093351661211453621944036749672545004611825744299547977771362753288169167672261364483261308696951836172096712620642133921240642973980612827600923963724552266490262208827855454877236141196056671251183982225274958582707142117388654270355583147596568347352048333825551647227047070886365385510644409063507935612975868494790808332113,24609724016629335046260796444802330079058585327998028876446459639234676718486457214561871056809341598266836479654146672163656628449156780613729071296198549246062761047717254856788283883733449724921088),
   (83,1004868655852226340046849725429463879645006418275855338533055893877321405529719208509833340958220812241432252198968219761211301824802628031124223146530145792618046936190324912057697000668727192072955645981328835140970742697874868995815493948435107143284667716206894715466800043568149605105247119965069577745519954172463571839909871406331912012015121236554566393398484388420723041758418757681987830488479896642016707745579368881507851218039633665,24010552074038012113057324334031004488941303645340262453394405366863699281325796670904019159234521223857854800570215740451861677755725612339930949781667479445989387229907520603141224270098173943547140),
   (82,1059561800554066113567313834012308992643719831907964714194767577470976497574612202820736286673307823667194626900473782232497992087858164349719594295310362561989771651004660992163187892109855735231126305581227193116804279476114588007536655124465806738042422340164415130996534130155352314444414406940387544079422446272230443621794960131908604138778065632270662555623470174742609062087077355448787667470060412401063098278993224700265894474210896033,90095964051864321691307357288023988832035965081257645310796644146673551778859458453357985168684685347853052158125912056568635091741950371544554037071521356619505812474641419595712377348547194258176)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1381 : Link pp1381 img1384 img1381 :=
  link_of_trace tr1381 (by decide +kernel)

private def tr1384 : List (ℕ × ℕ × ℕ) := [(84,95886193993381688725842839099791769692748553506169253907800429198032955040715031498901649521340757361002601484174714519990271736050180096738802600789424291780904166557596807781565418749657826099680397384209716755553115053150149785386302426681678422896472671731811715392409473793110030280442214688778081838428689430461937872942621305682865204622782444146165728641634996130472997236356955761976509937713458407589872079735115168998388767131885847711523828945,6377837424238867435351964561502724176933226848630481282502856536969218156086261635134932781440912145675887229870829907232589940773365035626094996060456004088831489776465310436835674768448560598935142401),
   (84,358802605367905106915297713318991372272433501981203764864608888148067624197671532035293241158472997873821939881975488633666126250454692623641778745733832466866149409901372955333857958260116931330041659758214595288085571724714971606614943448264324290220910265620963755100256111281999894846452321232889577133962194596873110875904530282378896558996096409742168918890532239609390199030241414090833161451556089330057680315328913447666503660357043643253521,6301006211618259150430512398278750425105194270702520830149595535190711171199043461735601449577559672298135337206133013303038211007963426261001037583690883936189405651213179620716366627363570823565869574),
   (83,342930429536475716943247610285966496136230882640324026575109445611565831828195873056397364388490810207977253187403802985643573641933071851854725866185464961044234037836824196411171656367183243024930344711208597934943747176141606564265694437662536898752474763342054981866255708807266190971770857537847946582338813177902280499348533412169140978695767270141417156292519502674509452194669734343985595899286998296227198564725686275684116162216664601226241,24604992070782506812472550759455505034222478613020601773160319475896654010352504604316483526912268458523674903264094367010808949108127102104731584812709617663287834917028287762429319626853496369252353)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1384 : Link pp1384 img1387 img1384 :=
  link_of_trace tr1384 (by decide +kernel)

private def tr1387 : List (ℕ × ℕ × ℕ) := [(85,23098244296411894108732071921398070575991030237340851406697524439080574763128601706584228098556224425281677556585533503528277250706817733921903767306998883457742186269033864213253481854391237295107563560378143347255476205826924585314079725463084861857181786774014001674654931070095789837862916136589164307045839981195801831755205598640602482377655477264714534367192666585432530078918258548138256449974317203965562695836319332244606958541502188867608938602067273,1632883655479587502761393498147585977366305202979413388970260393226940053144441971093801246091098125217512553766396847069772948107159601327634993022145435175111536348801928968493193844771456494261695348995),
   (85,91426283269821664165586054310753503368059321566954636069089025363205597121150914032240174412748519167617137129212270353504034965200619880642216355276914052047230680936720455935473407040878628176408571982765569420250153404497548567428568001089473236485352227789555999096109202280352664468507397259762790613837842770307975790834645831631773923055162465726122716056199957789001958876510421881474945072776600256703940039894507564871389065357439989068641626849,1613211277159061560545020177681984544239363559715982018146338976803573735602288367963295940755493052614255817466465892174972444120513483984813032987388178554622963835166684824683299810990854122151351027971),
   (84,95202233173455886183735630052551004802435098081244113252904463073771985191773881216370854266836884050478343664875368658430285230517985474987266197419703845407198840350002258800655461943526019041436608167146591451094681985189570908608271655808003511231375319859711368241601535806921317750905474489571757679659023454578404713879400628143422433135630082114404976922913259640421445233182892730000900322879202974973683566317481894828828228623589953318021256769,6148509426383872404516184558009833768679282417623193584514948769687609881510626293925963892958354676306821473202465421353381234958399871708151512928069572519945346154438775548784270767637162698843161601)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1387 : Link pp1387 img1390 img1387 :=
  link_of_trace tr1387 (by decide +kernel)

private def tr1390 : List (ℕ × ℕ × ℕ) := [(89,1630817613324644331885877672894620005649106559465956405810462254941363060951640838545674938353157363511216877181489980610980488528681215574859089883590452126322611543203566743122189425765035254694594356824383449242163355922216734807513128660590100214048337739497068034330550477431667447192042536288698923886681690322364089764419873468092095838572938575040855013790581282849934037777043912054909108744431545923484671384618640458761738312652710006292981691998307941007782949,7265999764052436429731071768163924025449539090454268788446633198763997854607074140357635651313059574879634001999593676047563100614758926284283903189281169256989803486580772904149232125945097099609103150198536667137),
   (87,23042214463759116110839694324256552911510885843728925719303225407286268754182099874741557865258187733205233793540538864773558386541560262630915388163969889850680592851805982061671343700787377344538023947809632205584919851116530523885007961102416101337347605278125698903963922672643123616164748583825011136755078165439054019413013197887572993224955533386011669816738744501393516786790169558428216601449112344779004826240700318719425940318140057021270807686702353,107012663331614072388702768925041380157282999075342293172772355786166230988753014949086136943742241727073021671044871621045948510283833347372857840783203345533471647012464128083119728914485062730912373672052224)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1390 : Link pp1390 img1392 img1390 :=
  link_of_trace tr1390 (by decide +kernel)

private def tr1392 : List (ℕ × ℕ × ℕ) := [(91,113466513033468315946973813671852902608002622587250616769966406206487359231584706875131504906971616231814874225663491110936252507207443454073415064186062174112117376042411204917116689360011069518791588548489046830204969801768572493408891259448218878818377087099377812412831456304192386126904789291923831060273259687734063189296581961299059286444842945345142136038184776149816536709272876289358887109564473304155947724115747357097542516814025910645333449225593955758943841485852011089,487193226758505588166064307478188289258651457793781334006798342532510775737259099257773227491697017404263480123128836047907652032204457494218835967712480319777990906266914799942253643753655105820285039642282814316675073),
   (89,114305053874396111645556094485678540269271601267627534124282116191896754721178393899868313085965769511383114000538391008692977139842737763694319804485567922671918583164552715728925633801874123794037234065837383471433873753197678363653871137807061141651558055139551120740078731123821174877235688996480274593509593701245487357420888096498621869461229462655940553873285226160765731260861082206387274422087251636427549637284718383312631211393961311694248830845688361943655335934948571017,7434656724173220240722879680144215661433588439244379699574429380127958994084823966574580001686900904817311643284061739553355652269147946173154374362780850892656823787842384702821798089724942897783306684206548582656)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1392 : Link pp1392 img1394 img1392 :=
  link_of_trace tr1392 (by decide +kernel)

private def tr1394 : List (ℕ × ℕ × ℕ) := [(93,498268540932609470446998238854732227232298355486440378348367172810892037363030771672998825513677763306890388282222606476502788454574506568833769041146311488790624366661399823502394850254369122311301213070137010023073385981273140622596470087304309100530445886838842418190321096032214894832456202827346464594048515227155184522556447712545943039470333451872118752939274045450776767292892492963990286800579777375092937200578392640759533931852233423752628859592683272532178386047041814195359268745780274693997,33384579236812006577427292033806312095811800340886017904649676023894863728251900115950818166241091184630901310498478546978450485349154958756014662290059220453418142290129206419239183864304467278833100125279682883559046842378),
   (93,7636795542365334600144579171509228551482595805381697150456645562837619665480808629833438232082754162411759598755633504431487182849986456342948208643893676122891875568382091129302473520515451243574617160032580861664427584706686373452399409038689968134711678027743056914044297871851332834584232330057598098850391278601689352714457029691676013931051351777222858082335595011666848289924030950979630114364248599788362600569906709777467995520998762575159452988352366431885377045092654552244015096193,32658796684604956159111200600969512439863026772318899322162036108809014473679670112348203886656569992190410381403883183069039745865728805309190793438716457754660121829016352966074384625625304005397940260432161673152773228037)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1394 : Link pp1394 img1396 img1394 :=
  link_of_trace tr1394 (by decide +kernel)

private def tr1396 : List (ℕ × ℕ × ℕ) := [(102,40447696227839279373902502719665579009030102103455937228853776099984050370374931560355938096096636081860338808887554287465332235722970429984901075189195110012310573874938894031339436239179246963826241465406747476275182359367278751396115468871613605792419977250827290183829020091498390419393603001796308817372166873802848741708436414047556746662179494003851884226459872526984833976019604884914309685411060171663262367520775429735850083224965665757582649565947657824422885710814765935302060097309132811388574473943617,160981060217762559390947271522025531091894416675637674185923006240182875179771094840532174434916284947579382086195359412939838674304451827750209909356701976090671427121761507473488207822190749542212951661398984837782071942769621093968468295812613),
   (95,475348028563159076129407720846011726165338360898201145878986066397178275221804356680526101030980869771587630149506715260476890947814187263203157038202852818188075723400328754176854580582508229193397315947261532429256084160411791464294249288169677360794314330365569614324483451578485452868054154359584595097678705965660558340436944474491521461074980536335218747996601819780254125882601914755079665811158113449295177876667615771845689846376092683262927350180898610771184054161151500244295004073668085323385,2093221448571713982713573174253845701748557316026474308584846444460591525902275087342414369266294362200967374090213357559887980706675739672098765767133684553388837846895375292628338491475112651856837522554245709426229735529513216)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1396 : Link pp1396 img1398 img1396 :=
  link_of_trace tr1396 (by decide +kernel)

private def tr1398 : List (ℕ × ℕ × ℕ) := [(102,3102800247297807359578382196523245415570540047605251208553099291477887333469639794812874352510553662769639191150337559039232245005254503657530052546635716077012127830894700980969856675615187003920327579022460274758603469231193598234644557173238688154921835757978941423176751116429931167400394697859219925299365682446841969777378309687523970305765163110423319333010001856325238097874626833141863322511335471517610493671691485830515352681031991782643572938624570790054225625320181446811156195167692967239937148897589812601402880522693152519264470870296033,164548450485788883910945037673918854857981884147559892643145449969364685656889137229795480853229624061608351878109704741013952231063538650522491183297913699857300804338821593778560628286510871312822186754544278893254088839785992670621583143014401),
   (102,3233160142223911378161201543308212270121658592663704594538489999445343007522001829947396734141712453803150842115132107843755408824397792703305953490491222191228800042816183299605682971398481587262770513272280601610521478121407215340533295201835347988930674876469576374919945050322617106008732260168214456051520069149885082442647589682793390139406772959805636742209937361925391020823954424181789955163298464099708292541849509634116086191430042059472701474907364990152482742654449440898538791897702488173526199915604797995719189954138624702798379687903105,173077491711378509652906115915601201172594761099685712434905176021232471760372508326112284401935927056702232847387507742000981565806166221214789713904808687877946867965843823448878149267929103906049951887533615378064654402992339313798871297034241)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1398 : Link pp1398 img1400 img1398 :=
  link_of_trace tr1398 (by decide +kernel)

private def tr1400 : List (ℕ × ℕ × ℕ) := [(104,771479548782646510307087555442528965213658861042369568887152808764715838547633304404819383064518839787103800030324136712266985038659694169717467793534722757976897951148072426109610247798430588548082487825515476312714621894469063453162156049821461537872300369307945637506971258419480562126901121821724063435715420651486891889831784428955772874397057503888478398543012592371396126855851578746480831878926926900091338707403906257687096228826666155942837641715889367319640961211484668697859123331118536722168623728586121534901139704001726624098982080952832138505,11454248848672007296942794161150810900420585179957153937998410590402308156315864302676583799852458556323094204050117873169718449121792153221996679034709038438466532025778690976680263871943332085068211625261237513383440335299916748075789370925563053058),
   (103,2979521938581473075872679647921700273206235559854815663364836855679268243961134181624844362109123363769031793349707178315814121688356436488039017377112379239565800037288558553263586637354324812811146362538659221511826159932571757212957347716294892370304289344977667169707958816335388564456224191723276170924370782134695710754899357414515608046565833640890223149757353518103173863351881390170172225389952139970015952173313566613965353800157692704770110817199900057770160176360418561386537879871129761190524812683650325332444724760500666193092338520470089,25081791830120935458358352417917511753065593594076997842055567802813053996279064275234933525057294815161995763580154065331892729513482619424868785264161124237742738075332159931999997718560420685522512081935303700810252557550834191194044935201817601)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1400 : Link pp1400 img1402 img1400 :=
  link_of_trace tr1400 (by decide +kernel)

private def tr1402 : List (ℕ × ℕ × ℕ) := [(106,12772667531063321799310515048597511333853893773567515351061882119676383067186492661702145740795347721154491580521341941022502635003194907267758472208588678182181663687041873382580036929902864233919871456055974158018220686837198411015305507345371150940480714731555793054810578831188995473369131163658300029292710075927134566389757860371129279815997224300043935080776217720233925533933908535621616585087834491591192018398589913950796356910532609526329563008409677069238879705496541379718805920710620328417633614193140237703005400982456539726613419604751168801954715919859345665,750720360374944090940022581724874199209086432270337771518900653711861308752766936069686587180201734435149090043176952726463030518956245864559568613693327640580183573347499018710614401954109140264849479839512025074944354547618605625381868012750346264117255),
   (106,187913289045244699508057247192453658391221209086376516801778880867288228388968152900282553602212563592591123546090239320406263803817987879953432646721702581749760542660018036349375122081764566883778569536484457735588530993228675554245076034250599708782078875506623015722473080555383499487089065408697701185462444406532937073720621859114203166875237361176877278925602187872567476833298892697640573210125250503161511030342285631657223043436204894611699731463675386632528228150299970498294850471122573154291232066587212158738875249518978009651471911120088745063516553,706789845345734594465077714353099701075370939291091898797126254278019015832183284808260016481830610551619185217399181172889017772870552634945215263649163930567496362650141116861931679396783830405798911226846070834871868170737585707947349083763983824258563)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1402 : Link pp1402 img1404 img1402 :=
  link_of_trace tr1402 (by decide +kernel)

private def tr1404 : List (ℕ × ℕ × ℕ) := [(107,3405640824856686173796553917396889172095501961374964567285650490151027211910311797661119822865319293753597451722328705474886044925026206170156747855061575503273956631350721145764981234778452133650341841248618375577463770811395600925665640404145788422753048413374700992513072352358193414380439609873420558643510301059716365455629524455247231817206875340831895313580314718624654156598187077056961243901042723329876592802772053519154877882448598448887924690368292804264042019545053765323884866431157049575522231930066817476749233240646587114977922138091942217786067839856133936548929,194098288328551311038093483044693729205678250195968852412630413427672779582118872714900697302460302339057792359628212976092456742418414812355229913329093122349842890790861226065486485590838912265525411754500379004489875831780050324361853450659996272008562181),
   (107,12902335664970937096108858586839163321383890222853159444411374878642718504507367975452856648465817015010190256762956451828157021214830562133739741137873354360835725953983561186530197037305677856508073090440766689296000214968063008360972520991914151666210496770420808410114219243442538327024412517449152421926632267362195615524014843477684384351473589940955325828959006020028544591212004645312800393242078054311582429328506532238594939979915870993101119538499097234885133026122158568807930620656817145795643137288703914441027036893998279024498080149589677591989694840202105409,197837674276945008596239865690520018175581079221991629828614421210744512767712150716644971851960619353542160753244903764201156507285196234698852629276134721117611841892930887971386929288258622986445454934545163944854220356531857059852535062846010330108659201)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1404 : Link pp1404 img1406 img1404 :=
  link_of_trace tr1404 (by decide +kernel)

private def tr1406 : List (ℕ × ℕ × ℕ) := [(111,68708569406363938881204664406705097761037186148430545193894242886194607925327049236771889804175978042494707016653536241606673024629743822576264854223350305822801732142957269139409021633819712839860117201368415825966685158479268496792571880354083089103187510304187218912710029514259610635619793867441257270923412250949077874061366198831065601076928260258602461480509100664067992059021501664591366607128395741486206914726635617935548740841486446002636812031214793388091924082780003120060389836805261006516649770997684629285977476814607916339172768934265822498252281151843726847279622997852413003557,833742500355371757082392326499304334481275861836727241652640606718689734382951051487627016174235963713468233974280021624345701409098734268255903134454120351197483320620738875246797830672101401240453624781328896432259734117542907365762283206705050113094246399501533447),
   (110,3759558488784103896858977325203324915720373007339731217052185377535248634307356145951876727356506466100060841266216285280113497875647780118399764622315032982791052429839187698987766487994567672678544208220752812758303088261263254465672551665068933819888359670414547607980639213636656998381695865475573698574897127905171642503860730553205903085607843055210959077520271418448646907647544180421947236666076300264370108624109097752913899696873648215775072234659221415108430282225675256765020305391383467462178996381183921489339602563324961623976155815169244311577424682562130775673297,3350656604530463521380283065273244872457376871016889166215306796246813547684541993208439163703810264858174772356419530364441896742007782827950909403955420851575084035322946654407568825747776340945607029714063846593261690344269843628661039957134709668377465304252418)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1406 : Link pp1406 img1408 img1406 :=
  link_of_trace tr1406 (by decide +kernel)

private def tr1408 : List (ℕ × ℕ × ℕ) := [(117,89790411274765736862521171508860036422088835043302666163191755435358760695726185182479894729347455224144031266022685815857550886029488043012592001815560800919355909780437273077681090705095822601596229189585279389189620506577656339567268900515011248475942288192338709858420756917379121755779961540074064629533147778999015609997219826521096014531841293040269285773189316918401365830123170281736792490286778456801310425032049621838062901274395252916273747972989124077394931544719302200372469623732919346388638521201272347824388298157901025174165018560264628118565289532966009068764424415822305427716837592877876477893426839825,259645769393696395651671460548476339553526909303219442182548509212724175493908227515089050229865401506705067565298696656918584839117986578969321399425562435825774752024187308555571333948711140614731174862306757333364994423805544680293132053707082392236243964686964734015033300746755),
   (115,19241170338852246762720691291078171798870518209024869617632509765564961556577315781143978865037274412796705902953618728266445537011897762658348564404625244303303004399627497156126957770398889424075655082373540844307501238333775883556193775737762283075965183332989023470569737552417814111568440938815149102562944538207154401041011697495170003838779133522913049425999176307295659410635165771790717678435469206405089064566753493151778742091798130290742946030035534163286776781828569018916910227665054433458539132907085397273745258685603280950682691253958041906525938499828904161802883736458985183713200353,3788762171766719342909069151696571550125370433082773139470974234233447412532038572312169658720183831654491222310670534050816766683049713001347612539398778325422605535669135704968298738373027159517635605971161567736647256417048853266587427405237382244834724766129974422270118664)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1408 : Link pp1408 img1410 img1408 :=
  link_of_trace tr1408 (by decide +kernel)

private def tr1410 : List (ℕ × ℕ × ℕ) := [(120,369204585074385276052745029432083338155679833149548295174240236891531324772255771769917633902241966677350956171777462409514503653157077493384621837141080263146961212950650930736368408467291562506162751438251918053740288879258937883344444603173511499514179055561083396168985895570000633798509398993794358342591698454526666690699546963387425617064922943500635425989481404383721689897458078392059671901282497943670939336697417811948297402599941244667256679730585039553062280524438878359419550579381908258356656090024423539125570540433898463005307314827179323592233663475370662330832497873517475891495925206616309179669828578172508961580801186883841,4508999672453977221860341716067825864986091512883319871739757104387118184473922356839483617868901106310363896008009134594242644991661205109049109215715077360624416336019687840549801386460107641162681534309112756589858236831596569574096481958035162536723616885292285012852262171673341526547),
   (119,5771953811697512435739004146919268825532110787311682490712609617307784298783029125407992687555876926300130632893646973022638822479755733150791484766490045552245634270048440338224367624199661262002647410034179661788145749570847424955853244329549002059605376026544768436270081264238464737940854400486189968214973003184652357530243773078017707014522877634665276061936358198724876173618031699529214274956482820372008062018513292982316948857759873421293429075644239234965443519019422705144764096379778482762936257592384450527938166951615047826131710580353361080839546976415018772053812263718723198980183750335007863761316367277679960159033,17316455397975591436078275681539656992229860720036319350804524969808045394594913510658570293079981961056658372594282298068909934099880741088187909013605559806616355869630396755385970884420809253890308854172591585678011399447401026885178591999392351396575040505209064552365502641874405125)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1410 : Link pp1410 img1412 img1410 :=
  link_of_trace tr1410 (by decide +kernel)

private def tr1412 : List (ℕ × ℕ × ℕ) := [(129,1624010254875073782861644722777848584199778683572757379196855527850220106717623069692534226627685475562585243311110133637724072643176094664188351891808122085329936329702830986795696337075589334903712303797985006570433549623337498167098813297665994401587864585924941498098823362846650992629010886595064912588199361134581221961419711024367834463757879543447237534739685394079616228146196460767642354665188766409054710148708611853923407131995864572687886784382222339486064007624046929910195883960278525666125640807477239359260405869830261488028544660927273780953419803184126270988209202154516417957009501888146168684321443679785089700255930103597177369434631117640859929,21470830617873186208162312617523884257958890428877848203591611967672115039252954220017938896526177842218922479467443947970631954498923853688618186543436287979565319319459837985090090670421460580483845625308210429248592208534422405743530997875512200241791529211396324658237846211996238917069859802472037416176385),
   (123,90113579301647341866423112453029648556614771846679715242923986658781628439636712854714348675673757217177226022437812365343032153279233933270604118218876214287521863182834887569482398822103219701376373788703104803683779156509993985645125336211531158509764126140253313564000109488175020420932480562678373427598170650070728320681317528391856962599797221019561620679073626021921884467492655893817763248299287133996340898270741701806890426864958203924129121236178185499128076362571725464313746775703871903283027963393190116221223704859787466200937585299744608570851040633032601726410376697628613887715681183495651780824292364494492249035953626058974340953,75660955967934598438066950895844011103570176022581184611004915292915080153683248718121867624562823610637246077879184460119301432148948551634540881522660461111187688318049084832114024321039271985820431812494398650104220186924455643540774936126145868684307329884333752544582659224833105412569366784)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1412 : Link pp1412 img1414 img1412 :=
  link_of_trace tr1412 (by decide +kernel)

private def tr1414 : List (ℕ × ℕ × ℕ) := [(133,619570103514012349063330218173666153584315690248929920881929686712632238432661689626955444146077469418893544650946831370199894853923629381706178009838182460289372226358345991580958499856649384586424853978837160228217077696044702917591179494204044135882653438022153147516681473734395564063972139542733503601274743935402214581485400247631485510517128414494418047425011515649480754532624493365404105970640463649497485509724789292413419473711600583811583816291745585591834828892771605897710368006521903770957805446575307343169825853315862006861301955511263401401188874233501731600623002137237113640531826602576609666804080916501368007308885745507776274462796537393543000472470688315952288627000095305137,92994594230573417995384405230581058221702929660214153115383771200603315445092999626821979608037198574075919912483074014984629991243242884824876697911580331173169373298599406555499712753382185334894634531307682324444275096358959799131630469023469846223144227515227886919492132658628515450857544091968964467076432488567560)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1414 : Link pp1414 img1415 img1414 :=
  link_of_trace tr1414 (by decide +kernel)

private def tr1415 : List (ℕ × ℕ × ℕ) := [(138,3399572273996918281127813101444940985874710801215830823805693905200330831654743342027864453301823356062179689797930181005338665170716566173502848987576364260478251796257662182770950085385296929009962875275848337872420323575871021330597026852585232649659968549882506575823806170345840316080134892921800489197348758516202103947947810521623561191072227029767393327639989506680967974695247729709320683952009842164868544899684141820083940183290213376799932279248811463403249867832741877625660108537416636134733315982702134921615313813747466694884637328861591135044416707711124477793784292768182480546742414397253775884742319423665410081173935435942926949248254460045267532679813094966975941055755744540385026503760687168527313,112446006567778032020901924942416954233846091328118143694211839808809344379990219934472599402140921501384498745005469845628636086519276887459164712387915302407502912934672038614400543491911065418769700393891390179900158830880010250755385168969113324002469224296528851780689125033986944580820465482147938012777060206987930220370591749)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1415 : Link pp1415 img1416 img1415 :=
  link_of_trace tr1415 (by decide +kernel)

private def tr1416 : List (ℕ × ℕ × ℕ) := [(142,3961879123551470554805490649688277875203613934088382936839452430157507831691656542790406356836451971559151068636335121243648431003085354082398666534445580224521981009091204670421812180688239672761834674742977623592610683069729183799022084694617185683915869580633765340478130929147673592851556057639215390349904896345243229789713450758698937047068752885055773375061640976189857094129301764513346110580612813349547785136342439475719556904633004320201705245925313318714568064104768577125082240633049984865517666406136284685889838302516769227520634450419543747334933885083041150724427163906738115178781148152483072285582033985059665862014442004354406677110077197905853083157163139101139931946297604567376350510523372167238932322006858413511073859931765,501439344557276676029652056993256439618752037946564450410229626121955429908887681847563205415918033102993928273381099214866961184664419481441949720486083402374716525382487580953760390383981447707293841015386509431628672358011852240099141590192354146223308797723105686391502135905763464668786386642824199682307055444853418018692394826633641996)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1416 : Link pp1416 img1417 img1416 :=
  link_of_trace tr1416 (by decide +kernel)

private def tr1417 : List (ℕ × ℕ × ℕ) := [(146,18397045729182411874133310549976890239558020247703025846734981815010226921332909370394068814528947732402186131915421303048388395812097156037703720902971593349089101991289020627673995118803800531727211441738476659406426215255757851915255222032426983237215111013829562391612993667957814345035670853689324474275270194354290373362887598482153615544823696377855553243444218681992800065513233442112038473240333465348690969623766271905996570729714956584166794889080684607616932406449301460626275528314289785817754703264775476779334915019059279999240505792136567509484236405383685993020067967083325773966601114868911404002640498414322887433335842478683361788177951811648350370447729230286455149708531061938387406242676744466687068729649193681596422612529635040744167128288241809,2216490525882025230967965299391922429848334467007488016197199934784472882020236608128935065604539814267011916074095320948813173846418407502569303211555556581628651957108707460049331120562593492310071070853647299004518861024786153120343783605821457571978745261000325040716925735626741793193388053454867609889490882082134634090041998992601748977095868420)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1417 : Link pp1417 img1418 img1417 :=
  link_of_trace tr1417 (by decide +kernel)

private def tr1418 : List (ℕ × ℕ × ℕ) := [(148,83460671847813112292059377627812953311018145853208237987696877158518623107026837043144113981568456201961038478928375860757926598800795268679159129022742365147982709279332052316699387651316712653688184993849524100739193961690672464043693256642618883222382902327207918467878108326149485367646221610835431857813540210221631501731645334138256206450433590615376398774518749034413643802548603709461888553551426459913690811447762860236437145423137699290779786861962072629577288969088811291145405411896388003499333351613197138427680275624802918567922860606651072300183767640787832257961370410759186721163266670596597910514704758954647166000012653311991748363845247323719398399512343219797194513689173777730909851914668561021106378464611915552653282404907671203404346125541434868630789242465030542465,147344629352811432306472065471046565374694804800381258146059124200370702770708618193923554242071932491233284533351895717736333356834299040922066470608104431971725264340743610635177637399934583535583412806723676968111810726747477119859451750506894381286166475423617093496555836841584781067082326395340393774436912442595537114098527932525469122133105433641728)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1418 : Link pp1418 img1419 img1418 :=
  link_of_trace tr1418 (by decide +kernel)

private def tr1419 : List (ℕ × ℕ × ℕ) := [(149,5665775571741100927710305313529689770004295154481099442856446722170698565237974233375870597044805747568478320264484927743922125762824966650994762621848725485491959959365540236131433087069892192623707398509119055661833613317908635313094739491600276157391599941877647943124607372292038414590681395490312917030308501012513546240485489944835360917735431127760095196250966842553101509643947807155828068214383906069604578125275392562329431057479900399509155736872959756570146655887076238333161769813805358887881790823773919407447133755892727382827861416169956581284572416330184779993620884582309427958251600921006532286385438398414490103085564040374670388177885986631637998958090289680699019559447986987034913977006396333049692882281174413540545662459623141898820424680079530042590492256135705945097841699553,38247740031721815072296827222882943596784846687036240191567653202919730826627056467012447647055630921835412589349004264563252416875329012340126105888480000796024022280475477963113688283814937850285193228774093089475554944773497626954135238077882636763334886001252733651956513009929133206550670218622548194572895985974604197817053503461712449649326823462863874)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1419 : Link pp1419 img1420 img1419 :=
  link_of_trace tr1419 (by decide +kernel)

private def tr1420 : List (ℕ × ℕ × ℕ) := [(152,1501384484149935366721718352579216446719818424143324034890886557660525882271261809949996133900344495741768925083485860711329836578256987296195164989168323092652703031489693846629263755636219356192915654457161272459973637552543279296961668559558885185433222929223777136685966907420389817842986123476888320510614679277925733904692292191788743547054394572971925802944887366019973215721769886041094014047312731100025267072532219503944217340083411386619584392409395541044385609128039443601778213042392933482192203091976321425818131117762152512222246286054361492327083359746639317313342036293163477521985700294010115047661530639902654944204953366107547879072395431454505853085891458090173529166004612070535590330548574801345099051940504918212487776743796433530994817371193130713858328315998078418074288398184772289,654811413932120278320951050539706962917638891770738468102350312291561395894657220168045197201620152768514990669533754021987145280656033131262218049750781727952503469732319692012559107105375296879014225924986361247444293436603718720907012543476030981820812048087287269633791223792886678569163914781217985469652023740392989124898018826753790596620226113259228483095296)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1420 : Link pp1420 img1421 img1420 :=
  link_of_trace tr1420 (by decide +kernel)

private def tr1421 : List (ℕ × ℕ × ℕ) := [(157,25255019100462507282695396204392836410221586628569104270708830431301905255755885729332487832601130647947543944811335731876786802455082676094164625692902084942638292482579845285042563899884452822629546509719637380141566068243605671226365751268142986098229079647604152542312021905512128198780136039276363403325076974639972719772178252594465448113451949833353572737887486366647032004042051443906602937006260369676693722792106139188092697626951901474959233912849305494864512299788653836596779004697939184634163977865846314833595040171348073977200337025345355834523926831687228807366173160459646641067763080453492061394384077435860642936518676045887604418778563346532424251564656190144282845791243773752752222911261821911293406197011564962007108592843956921326805233006448216219694275276433304481865983171090498584806735994981089,685876520471553786378911664548316248856077356844782247841385254791724617056233951058906224859757206341764798829656870991768781909000365715433499379867787504011104133404564855026064480035643353671469393261961540635149805524962946757199302579187831670784827499061336674863107957592829758426290009866185554849147000167178146510481727657163058760065730755232352641513281926013324290)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1421 : Link pp1421 img1422 img1421 :=
  link_of_trace tr1421 (by decide +kernel)

private def tr1422 : List (ℕ × ℕ × ℕ) := [(161,34293381152991455209191350456663034219039453660608212225294326806502615289303238443684008827777926904127965086207206367939331112432367835835939718753735358449971865420201098674555630105898056019140800499601870343072418242482599424202439378649819634418325065572934785014966645872106469020711771833455696721666936910410737219559449355414056078220050865279187205789259937347298062174095406418609661850541835173124824284699472797128220220799272662143819348017806639294988838326827898582261145753998052266112995247902753723512703100076543962772132327440081922954840719572584852744402222133173177152214038168504544700718150467338956081284416775901561685619824642269937886525282976380771022002737351730374590838110410205570248638251818768281459879282653537441287299915158395731234620608167040844822242588353808878896560457532477229078142613217594919610509905,3114297876364587088421486654390126762507856573275098211418411238697439193880382676274654183095300861911621472457097096908458508542086929588604854040425034257452384019260908660894481840294982068090975402890262765593129110138682820556204481994918597021674715489556254085456648602376563323863238924604917945968316789917771093786353751333454936190123516889781054474946200681887666754686420224)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1422 : Link pp1422 img1423 img1422 :=
  link_of_trace tr1422 (by decide +kernel)

private def tr1423 : List (ℕ × ℕ × ℕ) := [(162,179632721573901675715261811127279382485150860369157519330044961138966054683966551775383509834820033578613375957776496689495653778358318232239342239965094040757886206160228556159031958639811624390694411495875829514361373846896907425687780480507084746114872730387561429873344293317307285660624527817563239240151185564193779947459908800806158243698278210759409812953392726162012214669538356188878420345538264522281691115051639545049674855709837345633444086686965284644020184221060981403198799143220147326792025987704161048574247496753502210800070636736823682615212688007966034432136253756390567681427916518070972837162170944939438193758950017387019847990138399072344532900600524718819459234814118929629892975838134769627302366057972523541200766164947284348632558561248690831695015879384260452051306286591082576741684641087645591942175718929222289431636760423318753603548903745,855937823512112916775220253244223978498215511835663543043927081755905676452326454200889570170722807006132774967450888975187130268637814474866715245957833843647976046017739671192612801123855792027943757875310989312088076512757874019948425909185785986288840486851931350174718287960187301993391194061771888270625319925356165804577069882740364394966943545430512465514238376598938403158214117889)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1423 : Link pp1423 img1424 img1423 :=
  link_of_trace tr1423 (by decide +kernel)

private def tr1424 : List (ℕ × ℕ × ℕ) := [(166,44335888424203821762482132885650171777810625191106587242559963764898157844091222929492374368017072845355221239580728411357463282262962037210606037646307464943180169009355852333645457367802779103043208060044245762908561192569753512345920140455815800766857420689697264364532991218899440288746588967948072656295207949915128878688816336250468462681421481550284444014298296746459358180776811349629487165132203447145406634441267076604431930678145289096512250951463334687326512160916497873292166026760015242068757597454234187811155415664428048847981217237571403470740276503420057092500603157610765034841935015170543031698972965938898247120313424071919047345040305017757103495109083128929651055658880450425024746579472022450083671405858371921688601602575306622627435995477266844661328315467400818453373195728653371742469244910918073706498827573388399314783738624442516480783275207710273,3699213171099790881045376433571939100134121741797786639113131435630362038272610751239120940735528425106365943764777802116159036686978093719450970581167156298708998779957417519703302820450726041745460545896225057882530375659695690685349955157359612095735684663444818878737120456402788221550687469663874625203287150428623080971677796896141896622431979529013731471146118999220434527208237801518603633665)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1424 : Link pp1424 img1425 img1424 :=
  link_of_trace tr1424 (by decide +kernel)

private def tr1425 : List (ℕ × ℕ × ℕ) := [(168,198426141250389534086305891941842245699769036176018826946964522564466232731200660776887784547378199044182469215780829003839892568040739910804770908067847774567826370686336764128423021689111215627622918194272184463950679437615681321232499073452420462429986657216148568757564516733442567808593808301934796271395878906903816734495818377703909303751037954896979606536790170087553469590811865313736328776013081354126250192899124813533046798751637950835185938228023878970434052891767965739170383312282022543327067052113574380943886802289224737800244125661171768215056262638830379513385449800729456594665180559609050331977448041380161657708810831498820369850446412450674089386314506416474330337196833877211945897702786201983483073556763422125497357002434707904894405595397416278706598416703515538548569311361342779559000322486791016844059271654712807394982056669100228000603715884297948630648724402135664097,248454858719842163123883864687288263843460149377374591016002344176580784992987525060424373848876720932845348313354146041589313779621929554319403731425189228495374925819653292775709846605419956003061588453716662656272558091744270750247855468502368640473497304555732221568313866089214277916402429228235955910850834954823966002158124352742053650168157998727398683676828955347286167205182217570455310549910023)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1425 : Link pp1425 img1426 img1425 :=
  link_of_trace tr1425 (by decide +kernel)

private def tr1426 : List (ℕ × ℕ × ℕ) := [(172,12913423733239560176056396877950440426161398540836596968985475365014628117203202699323029600116416511935970856415812252723764944414349108511890660642627112245184989342267083733554243912643968137519573955500057327908774422223938655398430465126879823508220235621486546834047197220386881050591123146651193157819613252571023837253826932852657323686304679179620408832959109895478110181356236051951894137318133688889566158855307305607179628745869658663834305053929547165675194255591615055815002759382809967804989194491013027377059988548143283500189148143038905781698537610522847731937171785083911678281158133367120015025062792115914281462917772729386816452201880535462098587361011945477592733397919392595019244124095281955212292277746363620367210313522614930334967962168410007853561880600395851929455648369983306094155126319032075754448690342241567945894279612188106769312566571382787186403152832005354636699900348641,1079839486440636909169566027652705482275463944824707825474879997331903357870091455627162666473336886884460700022367594429580914898740395289894239101944522163442109163071594894546546002805670579185931825762096362839251626216692736259554262015394981222653930803820931686449919291060041775469789170369381837260972172508252172106722703218205841588832845719865875487465981193055934151040410940254771247298348339708888330)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1426 : Link pp1426 img1427 img1426 :=
  link_of_trace tr1426 (by decide +kernel)

private def tr1427 : List (ℕ × ℕ × ℕ) := [(176,56749923480799499033367391371847887979205840287614328082065834697601085031691141413068699561836125675912105025654932256487269843475071004384174911557890400615474246570130132741153040620263578895469163109103496273018214077135583752497746210194497429903385651295570639693854696766752341336635234708984594863329726972474916974700562671192853131403442685449051543860511948911261875853727360482571922067120507616356020266530209327788007595562573914823136011073255519215147247469872761454745897214279521923326395654869944792336404169848562840775216729249856251342112074832784982011285484841881873894335524067517053109854581054379016017909890111164070397018364612327377592090357477439647186870921763705350590186621901977318427721756811487677199806787912426228521559347247557089047290457977557914179815534168278407392390090130693815971370255243894802363092348990663717211886993292904131420310270205823828175150115963399748621633254590808705,4390260372743832231321516051943765638226383541527091998862194612161625592894092468537584046010693352701560822940672174831441844044155414709829653662740214148998151289463623800774752137835092050439104973559164050228636789558917982859444708183257521865014525857314901070600029779359073916975825211873076195031753508703313558453614212334909132137697304221114516496965008147560113812539567617569357733359842344702246233831706121)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1427 : Link pp1427 img1428 img1427 :=
  link_of_trace tr1427 (by decide +kernel)

private def tr1428 : List (ℕ × ℕ × ℕ) := [(182,254178943925980299206832000774896548880174352634332132881909222766172092037538684319456479470312133666620006701296250029596617675842910151522407923187028806110332225761312556157575796809211969255697441352259811189462816642377869834602903706957564890318744590052774108037725235450828200694777684939541478765253006897929712912713875828023474526469802993030687304998647798804527492503156461558262817084800250595794672613913898212846458144880011460755718134916416268754514174613078699010367758447573823700688361603356639595968869801729565496567935109413992213622389370106441524773634393731969731193740355259704620752779861569709277330483226787060944484372424705141280542513734397709356885798635739665053550627624134778201572430142336673371613120837711538120548202676204303046940926353703671014920632989163565892591415663432027405794038861607068101390315049474772211255162233687662453905692528218255692873475906534957247386429134080414909542812397032406548697,1102529373889921745606879136421705440322135963274522990410309453815576309306838190920800284226980838361782311636006153696632429879131367272132722693976661505681498640254501108575144217036530161807854462957811119702072551723192465669276437797499061499545228694201897792214837156080593581356707145887072033439600049666570386477271277064218678959630794186965941403390523322686404119904948814964550338884716517026568881386528933407817112488971)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1428 : Link pp1428 img1429 img1428 :=
  link_of_trace tr1428 (by decide +kernel)

private def tr1429 : List (ℕ × ℕ × ℕ) := [(186,89856801649700897291626334128407277454082966816202487723856479394441755765763045826873892698388821851420380640532144694046138253186670253238006924843881346688483141796516946673951543763721490544583256307395618533556324329203952611504693813223744366909632630518577916643025703673566845942046941453602764404051392610926740708408117072588631177154091849459026215613323403946646101430887417895339843650830209679235506514734898142361037935694870228307340407534928131400743138339972763465839222387250457625260678731776182033095176974566028420731255346434719737826493087882874811164347235963036918088115104501917679362001006010413797707703059698396359665562224038756062213326980730401673565299412919505002475218420718430437072655833235168659689276206463593561341307519856682574615533194025586110666373722348560039650255082061167682038550616406913659729841334082654994463652925869463674823133358616338170361276281278398128574990363743801298922209940298724188175284938072984544757350525814736353,6075802396990014008140830387215884126138821740723165559066308180838095605703083464765314427642488851427230789302641382923631095747117938004230556514801068430758147506071835589142684620114799691608310573119181180358498195982864117733687648549534563876060753753673682548425084438541873815030911803461520652995326506662257138999152236709199960958391871435722483873771655149639427261553359025978232809094279645220575069459529459492332573419774795187457)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1429 : Link pp1429 img1430 img1429 :=
  link_of_trace tr1429 (by decide +kernel)

private def tr1430 : List (ℕ × ℕ × ℕ) := [(190,430557887107547855904179725835132910912136585895504155274479642272977512366191159062929382659711842923666379557902715938761396888220592728681665547140969073370482259762742833297188930006325715464324745499010408915401443335786177563387892054296439104990138622840758632545364245613970723465858514882225140122056305463074987318244649194518353456438027481332200052116011135396004142840569377800907627998628989385045998047346592615448781545359341510611949762202148540439937208136260893963203954974868439379731142376152326630995113918153364080098009612993168984308572949838424337723371908177633723802431057896038035928240905758978990554820907085393868665144241937728779214097418848835805918648668638218316246423724173472789905727462240440398682729472930519191186907428924140081030194419319054084719750493483486832863464529747220579214209880274222194539150802707267569120144251303953484627864826727726859038678842200331025027505012238876119269829800106864988774565495679448654362162750347022346811095450021829829233,25226663130884937220784571649128594176484101685459625106379441231309181254002617086657484291708063473403047685143359836049437542406827557113236652063361649822371298367626971635235028061409038614860093225508929770631955488933432274997261610046893870806921802084552639754317489380752651834928076841896724937502119626057251372786820296856327660760030857138763875078051545620261186256627671261998535328201289881603142097020724371829903323136650210199028034240522)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1430 : Link pp1430 img1431 img1430 :=
  link_of_trace tr1430 (by decide +kernel)

private def tr1431 : List (ℕ × ℕ × ℕ) := [(197,2492892441110517053926488434163787834034248919358172024886481179336526495744581991900634681557700113212107871277953208469454052821038168760883931920097362032147265232146973894150353630813206870506849315875768676533859684344019193993475750155990874282207689947793762308771880695015806170006076773185269338766352795967675759782641141120394920033808538045250759199238401738967143739699942814709696574975533513943670701488712574917826096745302398559675780379463039457879286929056615076776920146307803930691721205367470628416975265556280111296862945596621014909958095995620020210220837488991462864444750335002038990531265610773137769229170701147269276356417643298642281362360571618122636799599411333120964891194994604619185569130535739308030276414582212687711360636904008753927548025538903322977139512880977738941778075001511503449262961154433658883312744756104055091701093009562588533904329365759235210755150931592583452897240301797899811110718499015558634703854808224686163131443063833525815442680414575096754989221121038640935631809,1964119131991219884731163234736644513692059052888449738353720848979376045910379595312576275480143612968965789264854055412859670445269294527423850519454494433648825700014704968576398383402361808408800059824915385126442285000814566268090179426221139551397100651570734469316612128530919391145310450078354453178040249896233717335185111734636075085543422789663873522469624061780676400766448645594213591234611601403392195669475411430887736137651582511792756108602177230689557218305)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1431 : Link pp1431 img1432 img1431 :=
  link_of_trace tr1431 (by decide +kernel)

private def tr1432 : List (ℕ × ℕ × ℕ) := [(202,199709620675101565252504936418586951634970348704445883981676548909097130367751181228076532907284447106824041165018597580864789316394470977263080420809367880834270778895424393637885534656194722801580995975159904930203145288951787079502323850318903236634624793171552145980976604045717249345655973968786197475636610087765505738898181142046839814389030717054662331001660321300949276411426554644597827844507828785430025597072460365398125993649469416561747763408457826129420209745028684841154650856788342993208196224512223797184071868608082438431677269782803975172210091293016736093938309497837575885410493481089335056143661852202340545573436211647687621413250999852479614649657427731753189354377208808180738805671638656360756109422656435107080913308827770578876735847991163514511589280628981293283751337496969233340479517385216888700209558839501088602862866503754533186230138321542394626016440507812417312055224783088304487956434694716805909851920649927402168440082673088391703759543578698077814535712778876644483183152895830200721735547390465457059765559217632473466045057,2239650203281815748304019615219495390718837659492036122921611356925909317378441853499014025312032192279379138104502136797542417318917113733202147223487172793617395930978831289211499217678288135248004076924309994994853797758639201542888840336028422625189664038818108038450606253880912468516033941596676951212835082608698750549407778440198208822573597775636826315527997232405517174322210538727875378544827423208783594525437251556101894841758926330832386495216645771763744543646835572412678)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1432 : Link pp1432 img1433 img1432 :=
  link_of_trace tr1432 (by decide +kernel)

private def tr1433 : List (ℕ × ℕ × ℕ) := [(210,240783671338688816634009745051568057122032038962875787760702132977619495233552239072580269118081020324968732261660914380085816693051876137865339924194457431503981973048617281727273646884383865335088428248847082939866971044055785305468818311734190979261051129767531788695583438660123607599547000693283290010913954889364332019033243309103108372370319331981616812746497756342889395433911889580003163774861157437898188542721516704092867380228962838030806308219189717572890853529971146940752820700120268038511442271973438311743110351598759083254587107732406019944772958316219382237801628438420111985325813895377273940846841931368240518285396192760263895604161444211903712824859086759742327788531794890639926125502007336438165122168453103124646978061248469911404621997180642112265285959709107954459643495190000805979333164726186146182645093949914841502033979752808733894376078037028058345676836730103312695968023865142615705106123154823407801773207598845863178017189558088878848690221880577426791700906146454857212383571050259246145194619712924639525646492741103904070198767524955602332157150306271225,42335406050827593347589385307615899070824919964835246514372027127519612147576849356088078647699948081171874615586321270589100209128602874655171759867291265244162935143479365496327238002450117436809998424639198832194133308751735547557469476551588335418237264195914557601441290533930508537000003336773380490088934414941648838586240236378470641682722146184717234252071838611522009338425533268672066310724500910958005002495595989978629274126363569458540952827977165532688373219508044827240168001971211922705153)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1433 : Link pp1433 img1434 img1433 :=
  link_of_trace tr1433 (by decide +kernel)

private def tr1434 : List (ℕ × ℕ × ℕ) := [(214,5485685424424316580804489808025354659772876746790965732944879110223009278760551564328147398112555595808175275104173723882389552908582818013505259962233507320202009047863281195063793870668113527110874353511196879595979301779605924922434038733087196029825027047429441615631010472108052096728314832269938971926537930514016653708952434138865583623504573166293378066308954613889545533877046212965304138656161855067641369922514268336150441122352369571169821155012891970675946628541005978095965664409578632132315344302234153007249178695811379345648815127380094356132635626556065303434831838807460560036758674152384617450458589825838685012143886787929237805499430474890927205327794711118278457781837659190808491433404767949570487676119164294817042705961130977110282014501972569381271701292072486799655886073970115033163455547455885380880722767728683627725911632224813256015146548962435045536458745462620150140043552902469783277873287653760087096864037395792942633791757746969508051263732078410007124298537311584249243759675530798429546254149458148830776579816429696639856626098639825008384111309273566905964240458776080687214292465635535599466977,189212781065591442828915254731039497154668747435890565062088160867063860523850459027192458229767192161019344882528429357410685222363903318143163868334301087165492143621500023744047106159717394532217907481192492036148337107428696964362084176436063967559219686158929314279683834735565299894305593562176683920258219870077853247921011501709718304720286270741699543440209821013032127275926329372861962228307744848804805295438264487841771658256497467331140801626588587592517842551337316127331082011150777788091471508014597)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1434 : Link pp1434 img1435 img1434 :=
  link_of_trace tr1434 (by decide +kernel)

private def tr1435 : List (ℕ × ℕ × ℕ) := [(219,26452500993331858690406578559344716902828965947347356983779020252537272239676986954817736973505057557772528908916976249967999794061381188931711216214978564339021813454524447018624303094716387569238416869281953600213435602783567075505259549999141363983809160681809636734177795369332716451169936044497724922854296677353958925763482109784424036253110550489712034958614815679827505818193065332593280651807364478913517767271645981925678289860756934573575968608953777054920836504537116762549160157181924491812259099276005560307869128409723729065125336921710902957765246446942295677804105706937202683433098866025311572931127256409265791534713834482931912693506146468597901650481135486019675739851058626522259556422183076136074189562398195832688232253992362757297204341326421159141206641980976089801857328220879419273945070921724388827063062727656904232043863029762164135208551175815883714305689556205729680367270066128976446181879205704764762133394098270247881485635925810477931825477657048476521647992985117572836306969686489370875751657259205881474833837911701931842207232433858271891630610108655255299752002805383191064201947650727056791426876167221705418270339129,211973080602452097906896899450209946186745202386270707113394541590423263447442894858007227498229228185095566100945438794764105546671044188969506648226916309078872389652953445755905458694537661337270658007153041862408107974425040904462288699845258615787591050124447344559469443383852442318285319161394636333206333072744106955030958411719878124142236388814874603385476439898788118943026622349063983159652917306377871159228414606233232184398188828155021595293733046099497811390221040871051062652641688648963376176937451894845802498)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1435 : Link pp1435 img1436 img1435 :=
  link_of_trace tr1435 (by decide +kernel)

private def tr1436 : List (ℕ × ℕ × ℕ) := [(223,30746214493290966544877066340925172507300607562214205063683145909740731993926882378643940754228115810991766936534376105822014356907133413880943506565483388004187437832323192228826709968104977201988846928277350652393467191664424441250545670989253572706580987239774549353294828967955171993743028225769967608449214715932637937382644885461899418259921025910164347930418662619427574582182960333192948010227741242684916852697000539829284769643225545368597653894254312020064494509869193001984384702834501703364696512862272210119299409179037880985281869151133487680999460839115557734539173857915993279485382264058552419406409429882058521154107556556979650523328834965901868691378314783253351621806052148173527597342757326575755824690316524179764913038095572030014719635506545057140953395714514006955246184407102243946831283150608170011982639952440074631978164045446641403432368626046455544271907370963909252486208687466849287277974257545007800430562405907129964852660879267717556724934125511939245313915467843996381229019984089115467121334888572637363277226318833629640440509000429123616687399460708015522904687766655072717196188239507125256464090758077271341870876050104916634559019023901947533,931742687862001328346579914175373450239715467730381347970622758986699353602387357817968695663901922919269755488380815188640443175071569848983373953272913438291137494107297060238730127227522495013652587129252319118094274449627191351297538841147517439950710611297432994135674475566760826405854424106643330748047819606824701612475721602688070422860377605584082015359775825907004141949603382582426966954332132478294565927088162877818887891195508416269666205767115303352842184766576586224737498522523132279957658256596019412095968926059397131)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1436 : Link pp1436 img1437 img1436 :=
  link_of_trace tr1436 (by decide +kernel)

private def tr1437 : List (ℕ × ℕ × ℕ) := [(234,172046771159041905018801671038507246312363871405951057403506953079398118456256940004744790637945109344120924044145405997497916114703098698251836726753414725203800519770598785776155665172076925877515644996739938128148155398449545410002529771383604633383230364890225518471800329953551608798167313647532199927970948491925491716816431217549749408579525797456956890103594812388980937348751627431426880728576258297188255572477630232792425453519132118825357591042747878411124834199103703003321933111537112328862767909306405491042969661065808372331429875723977722957411204438348376520316436804726303904611325578882424054974840962582662539565422782787174579914706463605552228568130180260562351027436947654404653334738004536368457628792032128588987439666025843260191757092749891873851083985605971661638907570413076742482998507654953088726207530726252502605552068552471347751330349644031865743177831059382254749294938668625293731414112602120972217801580776627050938628358934300074320235911671266843228301311082736586201958939608415887684893974700213923122891703023166159646139181443009405503987551755815975279770367573873257024824827914925104378651118391410716615338930157254368043010146535076914600799983243476124073737,293668331731223298406374752414797583793255031688955336355979761989804707125154415010659599836006315203906741177074340761387574123560455955223126262329563220610368113079195195441348985771409330553645336249101777885303989742624487968451627191385029560279451871896736258403488192155004529505392166826215213758241069814894741784929955253244509957597669482560071856748411480676071151542146866028531591661736244261801597074528036436685807178261581612914073168027742368355465957419493776519900747046417591885083125956413980007822040917634614054899973161022543023939193600)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1437 : Link pp1437 img1438 img1437 :=
  link_of_trace tr1437 (by decide +kernel)

private def tr1438 : List (ℕ × ℕ × ℕ) := [(239,66976350002750515482873540893797838474965843200917409231447493072811832255502262609981647835000553084548800393258407173966238468845980940465064611659882450966644117808934995503221306726280420506240266233579668047489167676380868275347344576028570661065937120952248355191508846448602776221289116205256798055035152055256652684061731940206928131438005143655605859027531286793763163662728587697183902939961803913699055611157327173165087413197613430202108394577971062371034083128606962980423698512693079376056423728617235093014249482039610037383031339701196298174024484805350496072573621647582499195422268196374941594597759188083363208271789813707743974174529943246145576532328654506488059603977371764028435205332559740029872452214570857981098340732219053634505351943732793383291584484825569900742171153107768043043203563577709411720505360648766830046732767986320525095996364235164572075765201917194109946600400300036196962355928777373013616798105452084346456464382882623284723996624533898119306836806277618790488142164212381949387848015194430417669787475679689734197752331178267133566481748477094066443904655393046618910969546609415998289401482475840007829887697475337940800558722789807354083168576214241568682706708228756932183982724131828595306813288700013767850617756881,338369106518604642687699248067067533474864780139888585412110814673689164053608203352640035411390521311323877307905863486881273955215989099886206796987971666583418671350694280538545664766455109783168243116168060214177578327154775389856647960372998810684764043896224395020659704933493701560485788345546080344051368334021029465340674654706019364080128526036087262110592196930288990751146393264532840877632690166506549449850832351791475959035410792802992044795771158018301641087045791498553614820624531367387737204248979766385188015717104432298932380534650998069558457539422060800)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1438 : Link pp1438 img1439 img1438 :=
  link_of_trace tr1438 (by decide +kernel)

private def tr1439 : List (ℕ × ℕ × ℕ) := [(242,82819268945548109082465782901980538055489019924157353951824830314894230505809905510406712401244564455044685574613608705942239348918777251664231038352491571449616807238160930568997250433263356094891580527975899102199793124930553124639592751451690393080036396190447236820466690158682866425351080444904723363724170894305914625074759865116991789308566562585589077157937726073095180893368286752503293127752393461011033895852961587116003978187092826751031463975326879931463264254493457952613802443101609884151359334834174365471999213974007166278755106735726510283868890548846393515236112890397114402729755562616715417807359371688436053500853812647085328066550994709545189431834695816591993445998957753210694618876898513116816511330324388361360304679668865309586904515363496913021902893790268081126706168441990877780999696979495014513253503007132625675672269009434567133514137997423878812356375866825336435214978084855993418308008843776896782231906389498578906944939886846995048385910916386507244613917723980349271237566245532729489799684971928081014774798316153109877230163396872455906544682154742449637770481225336665025682974465253273486128239087016757204066130279165106407756215494852821888569383572132988245584516237460703471547015130777158539475442510532783924090974357231722495694427099391887025,5808900043528323788491803209765506109162808673244988063065758082213530944307046202406345888559204761452330566848527001717570255659472940813002072226261662188451176693574306268657732399639757994972982300925822843823921517918743678435038770122765864710936859765874969872190714722009488776852278715803094139185160819443941236859464924495871983483242084920645144430034607300543195475284293503390614495238929950199298856794555656705382611229945120232190099790026266355949027249741461863676665264402529630554212350243262432969235261764964369943410773160526311970182413151191152827516125440)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1439 : Link pp1439 img1440 img1439 :=
  link_of_trace tr1439 (by decide +kernel)

private theorem runqsJ107 : Link qsJ107 img1384 img1378 :=
  append_link link1378 link1381
private theorem runqsJ108 : Link qsJ108 img1390 img1384 :=
  append_link link1384 link1387
private theorem runqsJ109 : Link qsJ109 img1394 img1390 :=
  append_link link1390 link1392
private theorem runqsJ110 : Link qsJ110 img1398 img1394 :=
  append_link link1394 link1396
private theorem runqsJ111 : Link qsJ111 img1402 img1398 :=
  append_link link1398 link1400
private theorem runqsJ112 : Link qsJ112 img1406 img1402 :=
  append_link link1402 link1404
private theorem runqsJ113 : Link qsJ113 img1410 img1406 :=
  append_link link1406 link1408
private theorem runqsJ114 : Link qsJ114 img1414 img1410 :=
  append_link link1410 link1412
private theorem runqsJ115 : Link qsJ115 img1416 img1414 :=
  append_link link1414 link1415
private theorem runqsJ116 : Link qsJ116 img1418 img1416 :=
  append_link link1416 link1417
private theorem runqsJ117 : Link qsJ117 img1420 img1418 :=
  append_link link1418 link1419
private theorem runqsJ118 : Link qsJ118 img1422 img1420 :=
  append_link link1420 link1421
private theorem runqsJ119 : Link qsJ119 img1424 img1422 :=
  append_link link1422 link1423
private theorem runqsJ120 : Link qsJ120 img1426 img1424 :=
  append_link link1424 link1425
private theorem runqsJ121 : Link qsJ121 img1428 img1426 :=
  append_link link1426 link1427
private theorem runqsJ122 : Link qsJ122 img1430 img1428 :=
  append_link link1428 link1429
private theorem runqsJ123 : Link qsJ123 img1432 img1430 :=
  append_link link1430 link1431
private theorem runqsJ124 : Link qsJ124 img1434 img1432 :=
  append_link link1432 link1433
private theorem runqsJ125 : Link qsJ125 img1436 img1434 :=
  append_link link1434 link1435
private theorem runqsJ126 : Link qsJ126 img1438 img1436 :=
  append_link link1436 link1437
private theorem runqsJ127 : Link qsJ127 img1440 img1438 :=
  append_link link1438 link1439
private theorem runqsJ128 : Link qsJ128 img1390 img1378 :=
  append_link runqsJ107 runqsJ108
private theorem runqsJ129 : Link qsJ129 img1398 img1390 :=
  append_link runqsJ109 runqsJ110
private theorem runqsJ130 : Link qsJ130 img1406 img1398 :=
  append_link runqsJ111 runqsJ112
private theorem runqsJ131 : Link qsJ131 img1414 img1406 :=
  append_link runqsJ113 runqsJ114
private theorem runqsJ132 : Link qsJ132 img1418 img1414 :=
  append_link runqsJ115 runqsJ116
private theorem runqsJ133 : Link qsJ133 img1422 img1418 :=
  append_link runqsJ117 runqsJ118
private theorem runqsJ134 : Link qsJ134 img1426 img1422 :=
  append_link runqsJ119 runqsJ120
private theorem runqsJ135 : Link qsJ135 img1430 img1426 :=
  append_link runqsJ121 runqsJ122
private theorem runqsJ136 : Link qsJ136 img1434 img1430 :=
  append_link runqsJ123 runqsJ124
private theorem runqsJ137 : Link qsJ137 img1438 img1434 :=
  append_link runqsJ125 runqsJ126
private theorem runqsJ138 : Link qsJ138 img1398 img1378 :=
  append_link runqsJ128 runqsJ129
private theorem runqsJ139 : Link qsJ139 img1414 img1398 :=
  append_link runqsJ130 runqsJ131
private theorem runqsJ140 : Link qsJ140 img1422 img1414 :=
  append_link runqsJ132 runqsJ133
private theorem runqsJ141 : Link qsJ141 img1430 img1422 :=
  append_link runqsJ134 runqsJ135
private theorem runqsJ142 : Link qsJ142 img1438 img1430 :=
  append_link runqsJ136 runqsJ137
private theorem runqsJ143 : Link qsJ143 img1414 img1378 :=
  append_link runqsJ138 runqsJ139
private theorem runqsJ144 : Link qsJ144 img1430 img1414 :=
  append_link runqsJ140 runqsJ141
private theorem runqsJ145 : Link qsJ145 img1440 img1430 :=
  append_link runqsJ142 runqsJ127
private theorem runqsJ146 : Link qsJ146 img1430 img1378 :=
  append_link runqsJ143 runqsJ144
private theorem runqsJ147 : Link qsJ147 img1440 img1378 :=
  append_link runqsJ146 runqsJ145

end FoldJ2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H4_R1.H2 := FoldJ2.runqsJ147
