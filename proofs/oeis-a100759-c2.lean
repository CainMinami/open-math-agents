import OMAStatements.S_oeis_a100759_c2

/-!
Disproof of `OMA.S_oeis_a100759_c2.main` via a compact kernel-checked certificate.
The greedy sequence stalls at length 958 (`q = 7559 ∣ C`, `(C * 10^4 + 7559) % 11 = 0`),
while `11` never appears among the first 958 terms.
-/

namespace PrimeCatCompact
open OMA.S_oeis_a100759_c2

private noncomputable def next (l : List ℕ) : ℕ :=
  sInf {p : ℕ | Eligible l p}

private noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | k + 1 => seqList k ++ [next (seqList k)]

private theorem cat_append (l : List ℕ) (p : ℕ) :
    cat (l ++ [p]) = cat l * 10 ^ (Nat.digits 10 p).length + p := by
  simp [cat, List.foldl_append]

private theorem length_seq (k : ℕ) : (seqList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqList, ih]

private theorem next_eq_zero_iff_no_eligible (l : List ℕ) :
    next l = 0 ↔ ¬ ∃ p, Eligible l p := by
  change sInf {p | Eligible l p} = 0 ↔ ¬ ({p | Eligible l p} : Set ℕ).Nonempty
  constructor
  · intro hzero hne
    have hm : Eligible l (sInf {p | Eligible l p}) := csInf_mem hne
    rw [hzero] at hm
    exact hm.1.ne_zero rfl
  · intro hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty]

private theorem isLeast_eligible_iff_next_eq_and_prime (l : List ℕ) (p : ℕ) :
    IsLeast {q | Eligible l q} p ↔ next l = p ∧ p.Prime := by
  constructor
  · intro h
    exact ⟨le_antisymm (csInf_le' h.1) (le_csInf ⟨p, h.1⟩ h.2), h.1.1⟩
  · rintro ⟨hnext, hp⟩
    have hne : ({q | Eligible l q} : Set ℕ).Nonempty := by
      by_contra hempty
      have hzero := (next_eq_zero_iff_no_eligible l).2 hempty
      exact hp.ne_zero (hnext.symm.trans hzero)
    exact hnext ▸ ⟨csInf_mem hne, fun _ hq => csInf_le' hq⟩

private theorem faithful_eq_seqList {l : List ℕ} (hl : Faithful l) :
    l = seqList l.length := by
  induction hl with
  | validNil => rfl
  | @validSnoc l p _ hleast ih =>
    have hnext := ((isLeast_eligible_iff_next_eq_and_prime l p).1 hleast).1
    rw [List.length_append, List.length_singleton, seqList, ← ih, hnext]

private theorem faithful_length_le_of_next_eq_zero {l : List ℕ} (hl : Faithful l) {n : ℕ}
    (hzero : next (seqList n) = 0) : l.length ≤ n := by
  induction hl with
  | validNil => exact Nat.zero_le n
  | @validSnoc l p hl hleast ih =>
    have hne : l.length ≠ n := by
      intro heq
      have hnextzero : next l = 0 := by rw [faithful_eq_seqList hl, heq, hzero]
      obtain ⟨hnext, hp⟩ := (isLeast_eligible_iff_next_eq_and_prime l p).1 hleast
      exact hp.ne_zero (hnext.symm.trans hnextzero)
    simp only [List.length_append, List.length_singleton]
    omega

private theorem seqList_mem_mono {p k n : ℕ} (hkn : k ≤ n) (hp : p ∈ seqList k) :
    p ∈ seqList n := by
  induction hkn with
  | refl => exact hp
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

private theorem faithful_coverage_fails_at {p n : ℕ} (hmissing : p ∉ seqList n)
    (hzero : next (seqList n) = 0) : ¬ ∃ l : List ℕ, Faithful l ∧ p ∈ l := by
  rintro ⟨l, hl, hp⟩
  exact hmissing (seqList_mem_mono (faithful_length_le_of_next_eq_zero hl hzero)
    (faithful_eq_seqList hl ▸ hp))

/-! ### Primitive `Nat.beq` / `Nat.ble` helpers -/

private theorem eq_of_beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  rintro rfl; simp at h

private theorem le_of_ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private theorem lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
  rw [h1] at h; cases h

private def notMemFast (p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    match Nat.beq p x with
    | true => false
    | false => notMemFast p xs

private theorem notMemFast_iff {p : ℕ} {l : List ℕ} : notMemFast p l = true ↔ p ∉ l := by
  induction l with
  | nil => simp [notMemFast]
  | cons x xs ih =>
    unfold notMemFast
    cases h0 : Nat.beq p x
    · simp only [ih, List.mem_cons, not_or]
      exact ⟨fun h => ⟨ne_of_beq_false h0, h⟩, fun h => h.2⟩
    · have e0 : p = x := eq_of_beq_true h0
      simp [e0]

private theorem notMemFast_sound {p : ℕ} {l : List ℕ} (h : notMemFast p l = true) : p ∉ l :=
  notMemFast_iff.mp h

/-! ### Small prime table and `Nat.nth Nat.Prime` -/

private def smallPrimes83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def checkSmallDivs (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs =>
    match Nat.beq (n % r) 0 with
    | true => match Nat.ble n r with
      | true => checkSmallDivs n rs
      | false => false
    | false => checkSmallDivs n rs

private def isPrimeSmall (n : ℕ) : Bool :=
  match Nat.ble 2 n with
  | false => false
  | true => checkSmallDivs n smallPrimes83

private theorem checkSmallDivs_iff {n : ℕ} {rs : List ℕ} :
    checkSmallDivs n rs = true ↔ ∀ r ∈ rs, n ≤ r ∨ n % r ≠ 0 := by
  induction rs with
  | nil => simp [checkSmallDivs]
  | cons r rs ih =>
    unfold checkSmallDivs
    cases hm : Nat.beq (n % r) 0
    · simp only [ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨Or.inr (ne_of_beq_false hm), h⟩, fun h => h.2⟩
    · have hmod : n % r = 0 := eq_of_beq_true hm
      cases hl : Nat.ble n r
      · simp only [Bool.false_eq_true, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
        intro h
        have hgt : r < n := lt_of_ble_false hl
        rcases h with hle | hne
        · omega
        · exact absurd hmod hne
      · have hle : n ≤ r := le_of_ble_true hl
        simp only [ih, List.mem_cons, forall_eq_or_imp]
        exact ⟨fun h => ⟨Or.inl hle, h⟩, fun h => h.2⟩

private def hasDivBelow (n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => if d + 1 < 2 then false else (n % (d + 1) == 0) || hasDivBelow n d

private theorem hasDivBelow_true {n m : ℕ} (h : hasDivBelow n m = true) :
    ∃ d, 2 ≤ d ∧ d ≤ m ∧ d ∣ n := by
  induction m with
  | zero => simp [hasDivBelow] at h
  | succ m ih =>
    unfold hasDivBelow at h
    by_cases hlt : m + 1 < 2
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with hmod | hrest
      · exact ⟨m + 1, by omega, le_rfl, Nat.dvd_of_mod_eq_zero hmod⟩
      · obtain ⟨d, hd2, hdm, hdvd⟩ := ih hrest
        exact ⟨d, hd2, by omega, hdvd⟩

private theorem not_hasDivBelow_prime {n : ℕ} (hn : 2 ≤ n)
    (h : hasDivBelow n (n - 1) = false) : n.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hn, fun d hdn hdvd => ?_⟩
  by_contra hd1
  have hd2 : 2 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at hdvd; omega
    · omega
  have hmem : hasDivBelow n (n - 1) = true := by
    have haux : ∀ m, d ≤ m → hasDivBelow n m = true := by
      intro m hdm
      induction m with
      | zero => omega
      | succ m ih =>
        unfold hasDivBelow
        by_cases hlt : m + 1 < 2
        · omega
        · simp only [hlt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
          by_cases heq : d = m + 1
          · left; rw [← heq]; exact Nat.mod_eq_zero_of_dvd hdvd
          · right; exact ih (by omega)
    exact haux (n - 1) (by omega)
  rw [h] at hmem
  exact Bool.false_ne_true hmem

private theorem smallPrimes83_prime : ∀ r ∈ smallPrimes83, r.Prime := by
  intro r hr
  have hchk : smallPrimes83.all (fun n => 2 ≤ n && !hasDivBelow n (n - 1)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hchk r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact not_hasDivBelow_prime h.1 h.2

private theorem smallPrimes83_complete : ∀ r, r.Prime → r < 89 → r ∈ smallPrimes83 := by
  have hchk : (List.range 89).all (fun n =>
      !(2 ≤ n && !hasDivBelow n (n - 1)) || smallPrimes83.contains n) = true := by
    decide +kernel
  intro r hr hlt
  have h := List.all_eq_true.mp hchk r (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.not_eq_false', List.contains_iff_mem] at h
  rcases h with (hbad | hdiv) | hmem
  · exact absurd hr.two_le hbad
  · obtain ⟨d, hd2, hdm, hdvd⟩ := hasDivBelow_true hdiv
    rcases (Nat.dvd_prime hr).mp hdvd with rfl | rfl <;> omega
  · exact hmem

private theorem isPrimeSmall_iff {n : ℕ} (hn : n < 7921) :
    isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  cases h2 : Nat.ble 2 n
  · have hlt : n < 2 := lt_of_ble_false h2
    exact ⟨fun h => (by cases h), fun hp => by have := hp.two_le; omega⟩
  · have hge : 2 ≤ n := le_of_ble_true h2
    rw [checkSmallDivs_iff]
    constructor
    · intro h
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hdp := Nat.minFac_prime (by omega : n ≠ 1)
      have hd_lt89 : n.minFac < 89 := by nlinarith
      have hd_mem := smallPrimes83_complete n.minFac hdp hd_lt89
      have hd_lt_n : n.minFac < n := by
        have hle := Nat.minFac_le (by omega : 0 < n)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact absurd (heq ▸ hdp) hnp
        · exact hlt
      rcases h n.minFac hd_mem with hle | hmod
      · omega
      · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
    · intro hp r hr
      by_cases hle : n ≤ r
      · exact Or.inl hle
      · right
        intro hmod
        have hrp := smallPrimes83_prime r hr
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
        · exact hrp.ne_one rfl
        · omega

private theorem filter_range_pairwise {L : List ℕ}
    (hL : L = (List.range 7560).filter isPrimeSmall) : L.Pairwise (· < ·) := by
  rw [hL]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_filter_range_iff {L : List ℕ}
    (hL : L = (List.range 7560).filter isPrimeSmall) {r : ℕ} :
    r ∈ L ↔ r.Prime ∧ r < 7560 := by
  rw [hL]
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨(isPrimeSmall_iff (by omega)).mp hp, hlt⟩
  · rintro ⟨hp, hlt⟩
    exact ⟨hlt, (isPrimeSmall_iff (by omega)).mpr hp⟩

private theorem filter_range_getElem_eq_nth {L : List ℕ}
    (hL : L = (List.range 7560).filter isPrimeSmall) (i : ℕ) (hi : i < L.length) :
    L[i] = Nat.nth Nat.Prime i := by
  have hpair := filter_range_pairwise hL
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have ⟨hp, hlt⟩ := (mem_filter_range_iff hL).mp hmem
  have hcnt : Nat.count Nat.Prime L[i] = i := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.filter Nat.Prime (Finset.range L[i])).card = (L.take i).length := by
      have hnodup : (L.take i).Nodup :=
        (hpair.take : (L.take i).Pairwise (· < ·)).imp ne_of_lt
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hxlt, hxp⟩
        have hxmem : x ∈ L := (mem_filter_range_iff hL).mpr ⟨hxp, by omega⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxmem
        have hji : j < i := by
          by_contra hge
          have hle : L[i] ≤ L[j] := by
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt'
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.mp hpair i j hi hj hlt').le
          omega
        exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
      · intro hx
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
        have hjlen : j < L.length := by omega
        have hji : j < i := by omega
        have hlt' := List.pairwise_iff_getElem.mp hpair j i hjlen hi hji
        exact ⟨hlt', ((mem_filter_range_iff hL).mp (List.getElem_mem hjlen)).1⟩
    rw [heq, List.length_take, Nat.min_eq_left hi.le]
  have hnth := Nat.nth_count hp
  rw [hcnt] at hnth
  exact hnth.symm

/-! ### Fast primality check for `p < 7560^2` using primitive `Nat.ble`/`Nat.beq` -/

private def isPrimeByList (p : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs =>
    match Nat.ble (r * r) p with
    | false => true
    | true => match Nat.beq (p % r) 0 with
      | true => false
      | false => isPrimeByList p rs

private theorem isPrimeByList_sound_aux {p d : ℕ} {ps : List ℕ}
    (hsort : ps.Pairwise (· < ·)) (hchk : isPrimeByList p ps = true)
    (hd : d ∈ ps) (hsq : d * d ≤ p) : p % d ≠ 0 := by
  induction ps with
  | nil => simp at hd
  | cons r rs ih =>
    unfold isPrimeByList at hchk
    have ⟨hr_lt, hrs_sort⟩ := List.pairwise_cons.mp hsort
    cases hle : Nat.ble (r * r) p
    · have hgt : p < r * r := lt_of_ble_false hle
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have := hr_lt d hd'
        have : r * r ≤ d * d := Nat.mul_le_mul this.le this.le
        omega
    · simp only [hle] at hchk
      cases hm : Nat.beq (p % r) 0
      · simp only [hm] at hchk
        have hne : p % r ≠ 0 := ne_of_beq_false hm
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hne
        · exact ih hrs_sort hchk hd'
      · simp only [hm] at hchk; cases hchk

private theorem isPrimeByList_sound {L : List ℕ}
    (hL : L = (List.range 7560).filter isPrimeSmall)
    {p : ℕ} (hp2 : 2 ≤ p) (hbound : p < 57153600)
    (hchk : isPrimeByList p L = true) : p.Prime := by
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  rw [sq] at hsq
  have hdp := Nat.minFac_prime (by omega : p ≠ 1)
  have hd_lt : p.minFac < 7560 := by nlinarith
  have hd_mem := (mem_filter_range_iff hL).mpr ⟨hdp, hd_lt⟩
  exact isPrimeByList_sound_aux (filter_range_pairwise hL) hchk hd_mem hsq
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-! ### 2-level batched prime products with direct `Nat.beq` -/

private structure PBlock8 where
  prod : ℕ
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r7 : ℕ

private def PBlock8.mkOf (r0 r1 r2 r3 r4 r5 r6 r7 : ℕ) : PBlock8 :=
  ⟨r0 * r1 * r2 * r3 * r4 * r5 * r6 * r7, r0, r1, r2, r3, r4, r5, r6, r7⟩

private def PBlock8.primes (b : PBlock8) : List ℕ :=
  [b.r0, b.r1, b.r2, b.r3, b.r4, b.r5, b.r6, b.r7]

private def PBlock8.Valid (b : PBlock8) : Prop :=
  b.prod = b.r0 * b.r1 * b.r2 * b.r3 * b.r4 * b.r5 * b.r6 * b.r7

private def PBlock8.checkRem (b : PBlock8) (rem : ℕ) : Bool :=
  match Nat.beq (rem % b.r0) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r1) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r2) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r3) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r4) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r5) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r6) 0 with
  | true => false
  | false => match Nat.beq (rem % b.r7) 0 with
  | true => false
  | false => true

private def PBlock8.check (b : PBlock8) (x : ℕ) : Bool :=
  b.checkRem (x % b.prod)

private theorem mod_ne_zero_of_mod_mul_ne_zero {x P r : ℕ} (hd : r ∣ P)
    (h : (x % P) % r ≠ 0) : x % r ≠ 0 := by
  rwa [Nat.mod_mod_of_dvd x hd] at h

private theorem PBlock8.checkRem_sound {b : PBlock8} {rem : ℕ}
    (hc : b.checkRem rem = true) : ∀ r ∈ b.primes, rem % r ≠ 0 := by
  unfold PBlock8.checkRem at hc
  cases h0 : Nat.beq (rem % b.r0) 0; swap; simp only [h0] at hc; cases hc
  simp only [h0] at hc
  cases h1 : Nat.beq (rem % b.r1) 0; swap; simp only [h1] at hc; cases hc
  simp only [h1] at hc
  cases h2 : Nat.beq (rem % b.r2) 0; swap; simp only [h2] at hc; cases hc
  simp only [h2] at hc
  cases h3 : Nat.beq (rem % b.r3) 0; swap; simp only [h3] at hc; cases hc
  simp only [h3] at hc
  cases h4 : Nat.beq (rem % b.r4) 0; swap; simp only [h4] at hc; cases hc
  simp only [h4] at hc
  cases h5 : Nat.beq (rem % b.r5) 0; swap; simp only [h5] at hc; cases hc
  simp only [h5] at hc
  cases h6 : Nat.beq (rem % b.r6) 0; swap; simp only [h6] at hc; cases hc
  simp only [h6] at hc
  cases h7 : Nat.beq (rem % b.r7) 0; swap; simp only [h7] at hc; cases hc
  intro r hr
  simp only [PBlock8.primes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ne_of_beq_false h0
  · exact ne_of_beq_false h1
  · exact ne_of_beq_false h2
  · exact ne_of_beq_false h3
  · exact ne_of_beq_false h4
  · exact ne_of_beq_false h5
  · exact ne_of_beq_false h6
  · exact ne_of_beq_false h7

private theorem PBlock8.dvd_prod {b : PBlock8} (hv : b.Valid) {r : ℕ} (hr : r ∈ b.primes) :
    r ∣ b.prod := by
  simp only [PBlock8.primes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv ▸ ⟨b.r1*b.r2*b.r3*b.r4*b.r5*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r2*b.r3*b.r4*b.r5*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r3*b.r4*b.r5*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r2*b.r4*b.r5*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r2*b.r3*b.r5*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r2*b.r3*b.r4*b.r6*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r2*b.r3*b.r4*b.r5*b.r7, by ring⟩
  · exact hv ▸ ⟨b.r0*b.r1*b.r2*b.r3*b.r4*b.r5*b.r6, by ring⟩

private theorem PBlock8.check_sound {b : PBlock8} {x : ℕ} (hv : b.Valid)
    (hc : b.check x = true) : ∀ r ∈ b.primes, x % r ≠ 0 := fun r hr =>
  mod_ne_zero_of_mod_mul_ne_zero (b.dvd_prod hv hr) (b.checkRem_sound hc r hr)

private structure PBlock64 where
  prod : ℕ
  b0 : PBlock8
  b1 : PBlock8
  b2 : PBlock8
  b3 : PBlock8
  b4 : PBlock8
  b5 : PBlock8
  b6 : PBlock8
  b7 : PBlock8

private def PBlock64.mkOf (b0 b1 b2 b3 b4 b5 b6 b7 : PBlock8) : PBlock64 :=
  ⟨b0.prod * b1.prod * b2.prod * b3.prod * b4.prod * b5.prod * b6.prod * b7.prod,
   b0, b1, b2, b3, b4, b5, b6, b7⟩

private def PBlock64.blocks (B : PBlock64) : List PBlock8 :=
  [B.b0, B.b1, B.b2, B.b3, B.b4, B.b5, B.b6, B.b7]

private def PBlock64.primes (B : PBlock64) : List ℕ :=
  B.blocks.flatMap PBlock8.primes

private def PBlock64.Valid (B : PBlock64) : Prop :=
  B.prod = B.b0.prod * B.b1.prod * B.b2.prod * B.b3.prod * B.b4.prod * B.b5.prod * B.b6.prod * B.b7.prod ∧
  B.b0.Valid ∧ B.b1.Valid ∧ B.b2.Valid ∧ B.b3.Valid ∧ B.b4.Valid ∧ B.b5.Valid ∧ B.b6.Valid ∧ B.b7.Valid

private def PBlock64.checkRem (B : PBlock64) (rem : ℕ) : Bool :=
  match B.b0.check rem with
  | false => false
  | true => match B.b1.check rem with
  | false => false
  | true => match B.b2.check rem with
  | false => false
  | true => match B.b3.check rem with
  | false => false
  | true => match B.b4.check rem with
  | false => false
  | true => match B.b5.check rem with
  | false => false
  | true => match B.b6.check rem with
  | false => false
  | true => B.b7.check rem

private def PBlock64.check (B : PBlock64) (x : ℕ) : Bool :=
  B.checkRem (x % B.prod)

private theorem PBlock64.check_sound {B : PBlock64} {x : ℕ} (hv : B.Valid)
    (hc : B.check x = true) : ∀ r ∈ B.primes, x % r ≠ 0 := by
  obtain ⟨hp, v0, v1, v2, v3, v4, v5, v6, v7⟩ := hv
  unfold PBlock64.check PBlock64.checkRem at hc
  cases h0 : B.b0.check (x % B.prod); · simp only [h0] at hc; cases hc
  simp only [h0] at hc
  cases h1 : B.b1.check (x % B.prod); · simp only [h1] at hc; cases hc
  simp only [h1] at hc
  cases h2 : B.b2.check (x % B.prod); · simp only [h2] at hc; cases hc
  simp only [h2] at hc
  cases h3 : B.b3.check (x % B.prod); · simp only [h3] at hc; cases hc
  simp only [h3] at hc
  cases h4 : B.b4.check (x % B.prod); · simp only [h4] at hc; cases hc
  simp only [h4] at hc
  cases h5 : B.b5.check (x % B.prod); · simp only [h5] at hc; cases hc
  simp only [h5] at hc
  cases h6 : B.b6.check (x % B.prod); · simp only [h6] at hc; cases hc
  simp only [h6] at hc
  intro r hr
  simp only [PBlock64.primes, PBlock64.blocks, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨b, hb, hrb⟩
  have hdv : ∀ (bi : PBlock8), bi.Valid → bi.prod ∣ B.prod → bi.check (x % B.prod) = true →
      r ∈ bi.primes → x % r ≠ 0 := fun bi hvi hdi hci hrbi =>
    mod_ne_zero_of_mod_mul_ne_zero (dvd_trans (bi.dvd_prod hvi hrbi) hdi) (PBlock8.check_sound hvi hci r hrbi)
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdv _ v0 (hp ▸ ⟨B.b1.prod*B.b2.prod*B.b3.prod*B.b4.prod*B.b5.prod*B.b6.prod*B.b7.prod, by ring⟩) h0 hrb
  · exact hdv _ v1 (hp ▸ ⟨B.b0.prod*B.b2.prod*B.b3.prod*B.b4.prod*B.b5.prod*B.b6.prod*B.b7.prod, by ring⟩) h1 hrb
  · exact hdv _ v2 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b3.prod*B.b4.prod*B.b5.prod*B.b6.prod*B.b7.prod, by ring⟩) h2 hrb
  · exact hdv _ v3 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b2.prod*B.b4.prod*B.b5.prod*B.b6.prod*B.b7.prod, by ring⟩) h3 hrb
  · exact hdv _ v4 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b2.prod*B.b3.prod*B.b5.prod*B.b6.prod*B.b7.prod, by ring⟩) h4 hrb
  · exact hdv _ v5 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b2.prod*B.b3.prod*B.b4.prod*B.b6.prod*B.b7.prod, by ring⟩) h5 hrb
  · exact hdv _ v6 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b2.prod*B.b3.prod*B.b4.prod*B.b5.prod*B.b7.prod, by ring⟩) h6 hrb
  · exact hdv _ v7 (hp ▸ ⟨B.b0.prod*B.b1.prod*B.b2.prod*B.b3.prod*B.b4.prod*B.b5.prod*B.b6.prod, by ring⟩) hc hrb

private structure PrimeBag where
  b64s : List PBlock64
  b8s : List PBlock8
  loose : List ℕ

private def PrimeBag.empty : PrimeBag := ⟨[], [], []⟩

private def PrimeBag.primes (bag : PrimeBag) : List ℕ :=
  bag.loose ++ bag.b8s.flatMap PBlock8.primes ++ bag.b64s.flatMap PBlock64.primes

private def PrimeBag.Valid (bag : PrimeBag) : Prop :=
  (∀ B ∈ bag.b64s, B.Valid) ∧ (∀ b ∈ bag.b8s, b.Valid)

private def PrimeBag.pushB8 (b64s : List PBlock64) (b8s : List PBlock8) (blk : PBlock8) : PrimeBag :=
  match b8s with
  | [b1, b2, b3, b4, b5, b6, b7] =>
    ⟨PBlock64.mkOf blk b1 b2 b3 b4 b5 b6 b7 :: b64s, [], []⟩
  | _ => ⟨b64s, blk :: b8s, []⟩

private def PrimeBag.push (bag : PrimeBag) (q : ℕ) : PrimeBag :=
  match bag.loose with
  | [r1, r2, r3, r4, r5, r6, r7] =>
    PrimeBag.pushB8 bag.b64s bag.b8s (PBlock8.mkOf q r1 r2 r3 r4 r5 r6 r7)
  | _ => ⟨bag.b64s, bag.b8s, q :: bag.loose⟩

private def checkLoose (x : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => match Nat.beq (x % r) 0 with
    | true => false
    | false => checkLoose x rs

private def checkB8s (x : ℕ) : List PBlock8 → Bool
  | [] => true
  | b :: bs => match b.check x with
    | false => false
    | true => checkB8s x bs

private def checkB64s (x : ℕ) : List PBlock64 → Bool
  | [] => true
  | B :: Bs => match B.check x with
    | false => false
    | true => checkB64s x Bs

private def PrimeBag.check (bag : PrimeBag) (x : ℕ) : Bool :=
  match checkLoose x bag.loose with
  | false => false
  | true => match checkB8s x bag.b8s with
    | false => false
    | true => checkB64s x bag.b64s

private theorem PrimeBag.valid_pushB8 {b64s : List PBlock64} {b8s : List PBlock8} {blk : PBlock8}
    (h64 : ∀ B ∈ b64s, B.Valid) (h8 : ∀ b ∈ b8s, b.Valid) (hblk : blk.Valid) :
    (PrimeBag.pushB8 b64s b8s blk).Valid := by
  unfold PrimeBag.pushB8
  split
  · refine ⟨fun B hB => ?_, fun _ h => by simp at h⟩
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB
    · rename_i b1 b2 b3 b4 b5 b6 b7
      exact ⟨rfl, hblk,
        h8 b1 (by simp), h8 b2 (by simp), h8 b3 (by simp),
        h8 b4 (by simp), h8 b5 (by simp), h8 b6 (by simp), h8 b7 (by simp)⟩
    · exact h64 B hB
  · refine ⟨h64, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hblk
    · exact h8 b hb

private theorem PrimeBag.mem_pushB8 {b64s : List PBlock64} {b8s : List PBlock8} {blk : PBlock8}
    {r : ℕ} :
    r ∈ (PrimeBag.pushB8 b64s b8s blk).primes ↔
      r ∈ blk.primes ∨ r ∈ b8s.flatMap PBlock8.primes ∨ r ∈ b64s.flatMap PBlock64.primes := by
  unfold PrimeBag.pushB8 PrimeBag.primes
  split
  · simp [PBlock64.mkOf, PBlock64.primes, PBlock64.blocks, or_assoc]
  · simp

private theorem PrimeBag.valid_push {bag : PrimeBag} (hv : bag.Valid) (q : ℕ) :
    (bag.push q).Valid := by
  unfold PrimeBag.push
  split
  · exact PrimeBag.valid_pushB8 hv.1 hv.2 rfl
  · exact hv

private theorem PrimeBag.mem_push {bag : PrimeBag} {q r : ℕ} :
    r ∈ (bag.push q).primes ↔ r = q ∨ r ∈ bag.primes := by
  unfold PrimeBag.push
  split
  · rename_i r1 r2 r3 r4 r5 r6 r7 heq
    rw [PrimeBag.mem_pushB8]
    simp only [PrimeBag.primes, heq, PBlock8.mkOf, PBlock8.primes, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  · simp only [PrimeBag.primes, List.mem_append, List.mem_cons]
    tauto

private theorem checkLoose_sound {x : ℕ} {rs : List ℕ} (hc : checkLoose x rs = true) :
    ∀ r ∈ rs, x % r ≠ 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    unfold checkLoose at hc
    cases hm : Nat.beq (x % r) 0
    · simp only [hm] at hc
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ne_of_beq_false hm
      · exact ih hc y hy
    · simp only [hm] at hc; cases hc

private theorem checkB8s_sound {x : ℕ} {bs : List PBlock8}
    (hv : ∀ b ∈ bs, b.Valid) (hc : checkB8s x bs = true) :
    ∀ b ∈ bs, ∀ r ∈ b.primes, x % r ≠ 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    unfold checkB8s at hc
    cases hb : b.check x
    · simp only [hb] at hc; cases hc
    · simp only [hb] at hc
      intro b' hb' r hr
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact PBlock8.check_sound (hv b' (by simp)) hb r hr
      · exact ih (fun b0 h0 => hv b0 (by simp [h0])) hc b' hb' r hr

private theorem checkB64s_sound {x : ℕ} {Bs : List PBlock64}
    (hv : ∀ B ∈ Bs, B.Valid) (hc : checkB64s x Bs = true) :
    ∀ B ∈ Bs, ∀ r ∈ B.primes, x % r ≠ 0 := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    unfold checkB64s at hc
    cases hB : B.check x
    · simp only [hB] at hc; cases hc
    · simp only [hB] at hc
      intro B' hB' r hr
      rcases List.mem_cons.mp hB' with rfl | hB'
      · exact PBlock64.check_sound (hv B' (by simp)) hB r hr
      · exact ih (fun B0 h0 => hv B0 (by simp [h0])) hc B' hB' r hr

private theorem PrimeBag.check_sound {bag : PrimeBag} {x : ℕ} (hv : bag.Valid)
    (hc : bag.check x = true) : ∀ r ∈ bag.primes, x % r ≠ 0 := by
  unfold PrimeBag.check at hc
  cases hl : checkLoose x bag.loose; · simp only [hl] at hc; cases hc
  simp only [hl] at hc
  cases h8 : checkB8s x bag.b8s; · simp only [h8] at hc; cases hc
  simp only [h8] at hc
  intro r hr
  simp only [PrimeBag.primes, List.mem_append, List.mem_flatMap] at hr
  rcases hr with (hr | ⟨b, hb, hrb⟩) | ⟨B, hB, hrB⟩
  · exact checkLoose_sound hl r hr
  · exact checkB8s_sound hv.2 h8 b hb r hrb
  · exact checkB64s_sound hv.1 hc B hB r hrB

/-! ### Fast digit-length helper and candidate rejection -/

private def pow10Digits (p : ℕ) : ℕ :=
  match Nat.ble 10 p with
  | false => 10
  | true => match Nat.ble 100 p with
  | false => 100
  | true => match Nat.ble 1000 p with
  | false => 1000
  | true => match Nat.ble 10000 p with
  | false => 10000
  | true => match Nat.ble 100000 p with
  | false => 100000
  | true => match Nat.ble 1000000 p with
  | false => 1000000
  | true => 10000000

private theorem pow10Digits_eq {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < 10000000) :
    10 ^ (Nat.digits 10 p).length = pow10Digits p := by
  have hlen : (Nat.digits 10 p).length = Nat.log 10 p + 1 :=
    Nat.length_digits 10 p (by decide) (by omega)
  rw [hlen]
  unfold pow10Digits
  cases h1 : Nat.ble 10 p
  · have := lt_of_ble_false h1
    have : Nat.log 10 p = 0 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
  · have h1' := le_of_ble_true h1
    cases h2 : Nat.ble 100 p
    · have := lt_of_ble_false h2
      have : Nat.log 10 p = 1 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
    · have h2' := le_of_ble_true h2
      cases h3 : Nat.ble 1000 p
      · have := lt_of_ble_false h3
        have : Nat.log 10 p = 2 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
      · have h3' := le_of_ble_true h3
        cases h4 : Nat.ble 10000 p
        · have := lt_of_ble_false h4
          have : Nat.log 10 p = 3 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
        · have h4' := le_of_ble_true h4
          cases h5 : Nat.ble 100000 p
          · have := lt_of_ble_false h5
            have : Nat.log 10 p = 4 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
          · have h5' := le_of_ble_true h5
            cases h6 : Nat.ble 1000000 p
            · have := lt_of_ble_false h6
              have : Nat.log 10 p = 5 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl
            · have h6' := le_of_ble_true h6
              have : Nat.log 10 p = 6 := (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩; rw [this]; rfl

private def P47 : ℕ := 307444891294245705

private def residue (z q : ℕ) : ℕ := (q - z % q) % q

private theorem mod_eq_residue {z q y : ℕ} (hq : 0 < q) (h : q ∣ z + y) :
    y % q = residue z q := by
  have hzero : z + residue z q ≡ 0 [MOD q] := by
    calc
      z + residue z q ≡ z % q + residue z q [MOD q] := (Nat.mod_modEq z q).symm.add_right _
      _ ≡ z % q + (q - z % q) [MOD q] := (Nat.mod_modEq _ _).add_left _
      _ ≡ 0 [MOD q] := by
        rw [Nat.add_sub_of_le (Nat.mod_lt z hq).le]
        exact (dvd_refl q).modEq_zero_nat
  exact (Nat.ModEq.add_left_cancel' z (h.modEq_zero_nat.trans hzero.symm)).trans (Nat.mod_mod _ _)

private def hitSmall (q zmod y b : ℕ) : Bool :=
  match Nat.beq (y % b) 0 with
  | true => match Nat.ble y b with
    | false => true
    | true => match Nat.beq ((zmod % b + y) % b) 0 with
      | true => match Nat.ble q b with
        | false => true
        | true => false
      | false => false
  | false => match Nat.beq ((zmod % b + y) % b) 0 with
    | true => match Nat.ble q b with
      | false => true
      | true => false
    | false => false

private theorem hitSmall_sound {q z y b : ℕ} (hb2 : 2 ≤ b) (hbd : b ∣ P47)
    (h : hitSmall q (z % P47) y b = true)
    (hp : y.Prime) (hfac : (z + y).minFac = q) : False := by
  have hz_case : Nat.beq ((z % P47 % b + y) % b) 0 = true → Nat.ble q b = false → False := by
    intro hmod hbqb
    have hbq : b < q := lt_of_ble_false hbqb
    have hm : (z % P47 % b + y) % b = 0 := eq_of_beq_true hmod
    rw [Nat.mod_mod_of_dvd z hbd] at hm
    have hmod' : (z + y) % b = 0 := by
      rw [Nat.add_mod z y b]
      rw [Nat.add_mod (z % b) y b, Nat.mod_mod] at hm
      exact hm
    have hle := Nat.minFac_le_of_dvd hb2 (Nat.dvd_of_mod_eq_zero hmod')
    omega
  unfold hitSmall at h
  cases hyb : Nat.beq (y % b) 0
  · simp only [hyb] at h
    cases hzm : Nat.beq ((z % P47 % b + y) % b) 0
    · simp only [hzm] at h; cases h
    · simp only [hzm] at h
      cases hqb : Nat.ble q b
      · exact hz_case hzm hqb
      · simp only [hqb] at h; cases h
  · simp only [hyb] at h
    cases hyble : Nat.ble y b
    · have hby : b < y := lt_of_ble_false hyble
      have hmod : y % b = 0 := eq_of_beq_true hyb
      have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · simp only [hyble] at h
      cases hzm : Nat.beq ((z % P47 % b + y) % b) 0
      · simp only [hzm] at h; cases h
      · simp only [hzm] at h
        cases hqb : Nat.ble q b
        · exact hz_case hzm hqb
        · simp only [hqb] at h; cases h

private def autoReject (q zmod y : ℕ) : Bool :=
  match Nat.ble 2 y with
  | false => true
  | true => match hitSmall q zmod y 3 with
  | true => true
  | false => match hitSmall q zmod y 5 with
  | true => true
  | false => match hitSmall q zmod y 7 with
  | true => true
  | false => match hitSmall q zmod y 11 with
  | true => true
  | false => match hitSmall q zmod y 13 with
  | true => true
  | false => match hitSmall q zmod y 17 with
  | true => true
  | false => match hitSmall q zmod y 19 with
  | true => true
  | false => match hitSmall q zmod y 23 with
  | true => true
  | false => match hitSmall q zmod y 29 with
  | true => true
  | false => match hitSmall q zmod y 31 with
  | true => true
  | false => match hitSmall q zmod y 37 with
  | true => true
  | false => match hitSmall q zmod y 41 with
  | true => true
  | false => match hitSmall q zmod y 43 with
  | true => true
  | false => hitSmall q zmod y 47

private theorem autoReject_sound {q z y : ℕ} (h : autoReject q (z % P47) y = true)
    (hp : y.Prime) (hfac : (z + y).minFac = q) : False := by
  unfold autoReject at h
  cases h2 : Nat.ble 2 y
  · have := lt_of_ble_false h2
    have := hp.two_le; omega
  simp only [h2] at h
  cases h3 : hitSmall q (z % P47) y 3; swap; exact hitSmall_sound (by decide) (by decide) h3 hp hfac
  simp only [h3] at h
  cases h5 : hitSmall q (z % P47) y 5; swap; exact hitSmall_sound (by decide) (by decide) h5 hp hfac
  simp only [h5] at h
  cases h7 : hitSmall q (z % P47) y 7; swap; exact hitSmall_sound (by decide) (by decide) h7 hp hfac
  simp only [h7] at h
  cases h11 : hitSmall q (z % P47) y 11; swap; exact hitSmall_sound (by decide) (by decide) h11 hp hfac
  simp only [h11] at h
  cases h13 : hitSmall q (z % P47) y 13; swap; exact hitSmall_sound (by decide) (by decide) h13 hp hfac
  simp only [h13] at h
  cases h17 : hitSmall q (z % P47) y 17; swap; exact hitSmall_sound (by decide) (by decide) h17 hp hfac
  simp only [h17] at h
  cases h19 : hitSmall q (z % P47) y 19; swap; exact hitSmall_sound (by decide) (by decide) h19 hp hfac
  simp only [h19] at h
  cases h23 : hitSmall q (z % P47) y 23; swap; exact hitSmall_sound (by decide) (by decide) h23 hp hfac
  simp only [h23] at h
  cases h29 : hitSmall q (z % P47) y 29; swap; exact hitSmall_sound (by decide) (by decide) h29 hp hfac
  simp only [h29] at h
  cases h31 : hitSmall q (z % P47) y 31; swap; exact hitSmall_sound (by decide) (by decide) h31 hp hfac
  simp only [h31] at h
  cases h37 : hitSmall q (z % P47) y 37; swap; exact hitSmall_sound (by decide) (by decide) h37 hp hfac
  simp only [h37] at h
  cases h41 : hitSmall q (z % P47) y 41; swap; exact hitSmall_sound (by decide) (by decide) h41 hp hfac
  simp only [h41] at h
  cases h43 : hitSmall q (z % P47) y 43; swap; exact hitSmall_sound (by decide) (by decide) h43 hp hfac
  simp only [h43] at h
  exact hitSmall_sound (by decide) (by decide) h hp hfac

private def hardReject (rev : List ℕ) (q z y b : ℕ) : Bool :=
  match Nat.beq b 0 with
  | true => !notMemFast y rev
  | false => match Nat.ble 2 b with
    | false => false
    | true => match Nat.beq (y % b) 0 with
      | true => match Nat.ble y b with
        | false => true
        | true => match Nat.ble q b with
          | false => Nat.beq ((z % b + y) % b) 0
          | true => false
      | false => match Nat.ble q b with
        | false => Nat.beq ((z % b + y) % b) 0
        | true => false

private theorem hardReject_sound {rev : List ℕ} {q z y b : ℕ}
    (h : hardReject rev q z y b = true)
    (hp : y.Prime) (hnew : y ∉ rev) (hfac : (z + y).minFac = q) : False := by
  unfold hardReject at h
  cases hb0 : Nat.beq b 0
  · simp only [hb0] at h
    cases hb2 : Nat.ble 2 b
    · simp only [hb2] at h; cases h
    · have h2 : 2 ≤ b := le_of_ble_true hb2
      simp only [hb2] at h
      have hz_case : Nat.ble q b = false → Nat.beq ((z % b + y) % b) 0 = true → False := by
        intro hqb hmod
        have hbq : b < q := lt_of_ble_false hqb
        have hm : (z % b + y) % b = 0 := eq_of_beq_true hmod
        have hmod' : (z + y) % b = 0 := by
          rw [Nat.add_mod z y b]
          rw [Nat.add_mod (z % b) y b, Nat.mod_mod] at hm
          exact hm
        have hle := Nat.minFac_le_of_dvd h2 (Nat.dvd_of_mod_eq_zero hmod')
        omega
      cases hym : Nat.beq (y % b) 0
      · simp only [hym] at h
        cases hqb : Nat.ble q b
        · simp only [hqb] at h; exact hz_case hqb h
        · simp only [hqb] at h; cases h
      · simp only [hym] at h
        cases hyb : Nat.ble y b
        · have hby : b < y := lt_of_ble_false hyb
          have hm : y % b = 0 := eq_of_beq_true hym
          have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
          omega
        · simp only [hyb] at h
          cases hqb : Nat.ble q b
          · simp only [hqb] at h; exact hz_case hqb h
          · simp only [hqb] at h; cases h
  · simp only [hb0, Bool.not_eq_true'] at h
    have htrue : notMemFast y rev = true := notMemFast_iff.mpr hnew
    rw [htrue] at h
    cases h

private def checkProg (rev : List ℕ) (q z zmod hi step : ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ws => some ws
  | fuel + 1, y, ws =>
    match Nat.ble hi y with
    | true => some ws
    | false =>
      match autoReject q zmod y with
      | true => checkProg rev q z zmod hi step fuel (y + step) ws
      | false =>
        match ws with
        | [] => none
        | b :: ws' =>
          match hardReject rev q z y b with
          | true => checkProg rev q z zmod hi step fuel (y + step) ws'
          | false => none

private theorem checkProg_sound {rev : List ℕ} {q z hi step fuel y0 : ℕ}
    {ws ws' : List ℕ}
    (h : checkProg rev q z (z % P47) hi step fuel y0 ws = some ws') :
    ∀ j < fuel, ∀ y, y = y0 + step * j → y < hi →
      y.Prime → y ∉ rev → (z + y).minFac = q → False := by
  induction fuel generalizing y0 ws with
  | zero => intro j hj; omega
  | succ fuel ih =>
    intro j hj y hy hlt hp hnew hfac
    unfold checkProg at h
    cases hhi : Nat.ble hi y0
    · simp only [hhi] at h
      cases ha : autoReject q (z % P47) y0
      · simp only [ha] at h
        cases ws with
        | nil => simp at h
        | cons b ws1 =>
          simp only at h
          cases hh : hardReject rev q z y0 b
          · simp only [hh] at h; cases h
          · simp only [hh] at h
            cases j with
            | zero =>
              have hy_eq : y = y0 := by omega
              subst hy_eq
              exact hardReject_sound hh hp hnew hfac
            | succ j' =>
              have hy' : y = (y0 + step) + step * j' := by
                have : step * (j' + 1) = step + step * j' := by ring
                omega
              exact ih h j' (by omega) y hy' hlt hp hnew hfac
      · simp only [ha] at h
        cases j with
        | zero =>
          have hy_eq : y = y0 := by omega
          subst hy_eq
          exact autoReject_sound ha hp hfac
        | succ j' =>
          have hy' : y = (y0 + step) + step * j' := by
            have : step * (j' + 1) = step + step * j' := by ring
            omega
          exact ih h j' (by omega) y hy' hlt hp hnew hfac
    · have hge : hi ≤ y0 := le_of_ble_true hhi
      have : y0 ≤ y := hy ▸ Nat.le_add_right y0 (step * j)
      omega

private def rejectDigit (C : ℕ) (rev : List ℕ) (q p d : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  let lo := 10 ^ d
  match Nat.ble p lo with
  | true => some ws
  | false =>
    let hi := min p (10 ^ (d + 1))
    let z := C * 10 ^ (d + 1)
    let zmod := z % P47
    let r := residue z q
    let rOdd := match Nat.beq (r % 2) 1 with | true => r | false => r + q
    let step := 2 * q
    let y0 := match Nat.ble lo rOdd with | true => rOdd | false => rOdd + ((lo - rOdd + step - 1) / step) * step
    let fuel := match Nat.ble hi y0 with | true => 0 | false => (hi - y0) / step + 1
    checkProg rev q z zmod hi step fuel y0 ws

private theorem rejectDigit_sound {C : ℕ} {rev : List ℕ} {q p d : ℕ} {ws ws' : List ℕ}
    (hq : q.Prime) (hq2 : 2 < q)
    (h : rejectDigit C rev q p d ws = some ws')
    {y : ℕ} (hlo : 10 ^ d ≤ y) (hhi : y < min p (10 ^ (d + 1)))
    (hp : y.Prime) (hnew : y ∉ rev) (hfac : (C * 10 ^ (d + 1) + y).minFac = q) : False := by
  unfold rejectDigit at h
  have hltp : Nat.ble p (10 ^ d) = false := by
    cases hble : Nat.ble p (10 ^ d)
    · rfl
    · have := le_of_ble_true hble; omega
  simp only [hltp] at h
  set lo := 10 ^ d
  set hi := min p (10 ^ (d + 1))
  set z := C * 10 ^ (d + 1)
  have hqodd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  have hyodd : y % 2 = 1 := by
    by_contra hev
    have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    have h2z : 2 ∣ z := by
      have h2pow : 2 ∣ 10 ^ (d + 1) := by
        rw [pow_succ]; exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
      exact dvd_mul_of_dvd_right h2pow C
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (dvd_add h2z h2y)
    omega
  have hq_dvd : q ∣ z + y := hfac ▸ Nat.minFac_dvd _
  have hymodq : y % q = residue z q := mod_eq_residue hq.pos hq_dvd
  set r := residue z q
  set rOdd := match Nat.beq (r % 2) 1 with | true => r | false => r + q
  set step := 2 * q
  have hstep_pos : 0 < step := by omega
  have hr_lt : r < q := Nat.mod_lt _ hq.pos
  have hy_form : ∃ t, y = rOdd + step * t := by
    have hdiv : y = q * (y / q) + r := by rw [← hymodq, Nat.div_add_mod]
    cases hr1 : Nat.beq (r % 2) 1
    · have hr0 : r % 2 = 0 := by have := ne_of_beq_false hr1; omega
      have hrOdd_eq : rOdd = r + q := by simp [rOdd, hr1]
      have hqm_odd : (y / q) % 2 = 1 := by
        have h1 : (q * (y / q) + r) % 2 = 1 := by rw [← hdiv]; exact hyodd
        rw [Nat.add_mod, Nat.mul_mod, hqodd, hr0] at h1
        omega
      let t := (y / q) / 2
      have h2 : y / q = 2 * t + 1 := by omega
      refine ⟨t, ?_⟩
      calc y = q * (y / q) + r := hdiv
        _ = q * (2 * t + 1) + r := by rw [h2]
        _ = rOdd + step * t := by rw [hrOdd_eq]; dsimp only [step]; ring
    · have hr1' : r % 2 = 1 := eq_of_beq_true hr1
      have hrOdd_eq : rOdd = r := by simp [rOdd, hr1]
      have hqm_even : (y / q) % 2 = 0 := by
        have h1 : (q * (y / q) + r) % 2 = 1 := by rw [← hdiv]; exact hyodd
        rw [Nat.add_mod, Nat.mul_mod, hqodd, hr1'] at h1
        omega
      let t := (y / q) / 2
      have h2 : y / q = 2 * t := by omega
      refine ⟨t, ?_⟩
      calc y = q * (y / q) + r := hdiv
        _ = q * (2 * t) + r := by rw [h2]
        _ = rOdd + step * t := by rw [hrOdd_eq]; dsimp only [step]; ring
  obtain ⟨t, ht⟩ := hy_form
  set t0 := match Nat.ble lo rOdd with | true => 0 | false => (lo - rOdd + step - 1) / step
  set y0 := match Nat.ble lo rOdd with | true => rOdd | false => rOdd + ((lo - rOdd + step - 1) / step) * step
  have hy0_eq : y0 = rOdd + step * t0 := by
    cases hle : Nat.ble lo rOdd <;> simp [y0, t0, hle, mul_comm]
  have ht0_le : t0 ≤ t := by
    cases hle : Nat.ble lo rOdd
    · have hgt : rOdd < lo := lt_of_ble_false hle
      have ht0_def : t0 = (lo - rOdd + step - 1) / step := by simp [t0, hle]
      rw [ht0_def]
      have h1 : lo - rOdd ≤ step * t := by omega
      have hmul : (t + 1) * step = step * t + step := by ring
      have h2 : lo - rOdd + step - 1 < (t + 1) * step := by omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hstep_pos).mpr h2)
    · simp [t0, hle]
  have hy_eq : y = y0 + step * (t - t0) := by
    rw [ht, hy0_eq]
    have : step * t0 + step * (t - t0) = step * t := by
      rw [← Nat.mul_add, Nat.add_sub_of_le ht0_le]
    omega
  have hy0_lt : Nat.ble hi y0 = false := by
    have : y0 ≤ y := hy_eq ▸ Nat.le_add_right y0 _
    cases hb : Nat.ble hi y0
    · rfl
    · have := le_of_ble_true hb; omega
  have hfuel : t - t0 < (match Nat.ble hi y0 with | true => 0 | false => (hi - y0) / step + 1) := by
    simp only [hy0_lt]
    have hmul : (t - t0) * step ≤ hi - y0 := by
      have : step * (t - t0) < hi - y0 := by omega
      nlinarith
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hstep_pos).mpr hmul)
  exact checkProg_sound h (t - t0) hfuel y hy_eq hhi hp hnew hfac

private def rejectAll (C : ℕ) (rev : List ℕ) (q p : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  match Nat.beq q 2 with
  | true => match Nat.beq p 2 with | true => some ws | false => none
  | false =>
    match rejectDigit C rev q p 0 ws with
    | none => none
    | some ws1 => match rejectDigit C rev q p 1 ws1 with
      | none => none
      | some ws2 => match rejectDigit C rev q p 2 ws2 with
        | none => none
        | some ws3 => match rejectDigit C rev q p 3 ws3 with
          | none => none
          | some ws4 => match rejectDigit C rev q p 4 ws4 with
            | none => none
            | some ws5 => match rejectDigit C rev q p 5 ws5 with
              | none => none
              | some ws6 => rejectDigit C rev q p 6 ws6

private theorem rejectAll_sound {C : ℕ} {rev : List ℕ} {q p : ℕ} {ws ws' : List ℕ}
    (hq : q.Prime) (hp_bound : p < 10000000)
    (h : rejectAll C rev q p ws = some ws')
    {y : ℕ} (hy_lt : y < p) (hp : y.Prime) (hnew : y ∉ rev)
    (hfac : (C * 10 ^ (Nat.digits 10 y).length + y).minFac = q) : False := by
  unfold rejectAll at h
  cases hq2 : Nat.beq q 2
  · have hqne2 : q ≠ 2 := ne_of_beq_false hq2
    have hqgt2 : 2 < q := by have := hq.two_le; omega
    simp only [hq2] at h
    cases h0 : rejectDigit C rev q p 0 ws with
    | none => simp [h0] at h
    | some ws1 =>
      simp only [h0] at h
      cases h1 : rejectDigit C rev q p 1 ws1 with
      | none => simp [h1] at h
      | some ws2 =>
        simp only [h1] at h
        cases h2 : rejectDigit C rev q p 2 ws2 with
        | none => simp [h2] at h
        | some ws3 =>
          simp only [h2] at h
          cases h3 : rejectDigit C rev q p 3 ws3 with
          | none => simp [h3] at h
          | some ws4 =>
            simp only [h3] at h
            cases h4 : rejectDigit C rev q p 4 ws4 with
            | none => simp [h4] at h
            | some ws5 =>
              simp only [h4] at h
              cases h5 : rejectDigit C rev q p 5 ws5 with
              | none => simp [h5] at h
              | some ws6 =>
                simp only [h5] at h
                let d := Nat.log 10 y
                have hdigit : (Nat.digits 10 y).length = d + 1 :=
                  Nat.length_digits 10 y (by decide) hp.ne_zero
                rw [hdigit] at hfac
                have hlo : 10 ^ d ≤ y := Nat.pow_log_le_self 10 hp.ne_zero
                have hhi : y < min p (10 ^ (d + 1)) := by
                  rw [← hdigit]
                  exact lt_min hy_lt (Nat.lt_base_pow_length_digits (by decide))
                have hd_lt : d < 7 := by
                  have hlt7 : y < 10 ^ 7 := by omega
                  exact (Nat.log_lt_iff_lt_pow (by decide) hp.ne_zero).mpr hlt7
                have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
                rcases hcase with hd | hd | hd | hd | hd | hd | hd <;> rw [hd] at hlo hhi hfac
                · exact rejectDigit_sound hq hqgt2 h0 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h1 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h2 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h3 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h4 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h5 hlo hhi hp hnew hfac
                · exact rejectDigit_sound hq hqgt2 h hlo hhi hp hnew hfac
  · simp only [hq2] at h
    cases hp2 : Nat.beq p 2
    · simp only [hp2] at h; cases h
    · have : p = 2 := eq_of_beq_true hp2
      have := hp.two_le; omega

/-! ### Literal prime table up to 7559 (verified once against `isPrimeSmall`) -/

private def allPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem allPrimes_eq : allPrimes = (List.range 7560).filter isPrimeSmall := by
  decide +kernel

/-! ### State machine and chunked verifier -/

private structure State where
  k : ℕ
  C : ℕ
  rev : List ℕ
  bag : PrimeBag
  remPrimes : List ℕ

private def initState : State :=
  ⟨0, 0, [], PrimeBag.empty, allPrimes⟩

private def advanceStep (st : State) (p : ℕ) : State :=
  match st.remPrimes with
  | [] => st
  | q :: rest =>
    ⟨st.k + 1, st.C * pow10Digits p + p, p :: st.rev, st.bag.push q, rest⟩

private def advanceChunk (st : State) : List ℕ → State
  | [] => st
  | p :: ps => advanceChunk (advanceStep st p) ps

private def verifyStep (st : State) (p : ℕ) (ws : List ℕ) : Option (State × List ℕ) :=
  match st.remPrimes with
  | [] => none
  | q :: rest =>
    match Nat.ble 2 p with
    | false => none
    | true => match Nat.ble 10000000 p with
    | true => none
    | false => match isPrimeByList p allPrimes with
    | false => none
    | true => match notMemFast p st.rev with
    | false => none
    | true =>
      let X := st.C * pow10Digits p + p
      match Nat.beq (X % q) 0 with
      | false => none
      | true => match st.bag.check X with
      | false => none
      | true =>
        match rejectAll st.C st.rev q p ws with
        | none => none
        | some ws' =>
          some (⟨st.k + 1, X, p :: st.rev, st.bag.push q, rest⟩, ws')

private def verifyChunkAux : State → List ℕ → List ℕ → Bool
  | _, [], ws => ws.isEmpty
  | st, p :: ps, ws =>
    match verifyStep st p ws with
    | none => false
    | some (st', ws') => verifyChunkAux st' ps ws'

private def verifyChunk (st : State) (ps ws : List ℕ) : Bool :=
  verifyChunkAux st ps ws

private structure Valid (st : State) : Prop where
  terms : seqList st.k = st.rev.reverse
  value : cat st.rev.reverse = st.C
  bag_valid : st.bag.Valid
  bag_spec : ∀ r : ℕ, r.Prime → (r ∈ st.bag.primes ↔ r < Nat.nth Nat.Prime st.k)
  rem_spec : ∀ i (hi : i < st.remPrimes.length), st.remPrimes[i] = Nat.nth Nat.Prime (st.k + i)

private theorem valid_init : Valid initState := by
  refine ⟨rfl, rfl, ⟨fun _ h => by simp [initState, PrimeBag.empty] at h,
    fun _ h => by simp [initState, PrimeBag.empty] at h⟩, ?_, ?_⟩
  · intro r hr
    simp only [initState, PrimeBag.empty, PrimeBag.primes, List.append_nil, List.flatMap_nil,
      List.not_mem_nil, false_iff, Nat.nth_prime_zero_eq_two]
    have := hr.two_le; omega
  · intro i hi
    change allPrimes[i] = Nat.nth Nat.Prime (0 + i)
    rw [Nat.zero_add]
    exact filter_range_getElem_eq_nth allPrimes_eq i hi

private theorem minFac_eq_of_dvd_and_no_smaller {x q : ℕ} (hq : q.Prime) (hdvd : q ∣ x)
    (hno : ∀ r : ℕ, r.Prime → r < q → ¬ r ∣ x) : x.minFac = q := by
  have hx1 : x ≠ 1 := by rintro rfl; exact hq.not_dvd_one hdvd
  have hp := Nat.minFac_prime hx1
  apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le hdvd)
  by_contra hlt
  exact hno x.minFac hp (by omega) (Nat.minFac_dvd x)

private theorem lt_nth_prime_succ_iff {k r : ℕ} (hr : r.Prime) :
    r < Nat.nth Nat.Prime (k + 1) ↔ r = Nat.nth Nat.Prime k ∨ r < Nat.nth Nat.Prime k := by
  have hmono : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime k.lt_succ_self
  constructor
  · intro hlt
    have hle := Nat.le_nth_of_lt_nth_succ hlt hr
    omega
  · rintro (rfl | hlt) <;> omega

private theorem verifyStep_sound {st st' : State} {p : ℕ} {ws ws' : List ℕ}
    (hv : Valid st) (hc : verifyStep st p ws = some (st', ws')) :
    st' = advanceStep st p ∧ Valid st' := by
  unfold verifyStep at hc
  cases hrem : st.remPrimes with
  | nil => simp [hrem] at hc
  | cons q rest =>
    simp only [hrem] at hc
    cases hp2b : Nat.ble 2 p; · simp only [hp2b] at hc; cases hc
    simp only [hp2b] at hc
    cases hpltb : Nat.ble 10000000 p; swap; · simp only [hpltb] at hc; cases hc
    simp only [hpltb] at hc
    cases hp_chk : isPrimeByList p allPrimes; · simp only [hp_chk] at hc; cases hc
    simp only [hp_chk] at hc
    cases hfresh_b : notMemFast p st.rev; · simp only [hfresh_b] at hc; cases hc
    simp only [hfresh_b] at hc
    cases hdvd_b : Nat.beq ((st.C * pow10Digits p + p) % q) 0; · simp only [hdvd_b] at hc; cases hc
    simp only [hdvd_b] at hc
    cases hbag_chk : st.bag.check (st.C * pow10Digits p + p); · simp only [hbag_chk] at hc; cases hc
    simp only [hbag_chk] at hc
    cases hrej : rejectAll st.C st.rev q p ws with
    | none => simp [hrej] at hc
    | some ws1 =>
      simp only [hrej, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      refine ⟨by simp [advanceStep, hrem], ?_⟩
      have hp2 : 2 ≤ p := le_of_ble_true hp2b
      have hp_lt : p < 10000000 := lt_of_ble_false hpltb
      have hfresh : p ∉ st.rev := notMemFast_sound hfresh_b
      have hdvd_mod : (st.C * pow10Digits p + p) % q = 0 := eq_of_beq_true hdvd_b
      have hq_eq : q = Nat.nth Nat.Prime st.k := by
        have := hv.rem_spec 0 (by simp [hrem])
        simpa [hrem] using this
      have hq : q.Prime := hq_eq ▸ Nat.prime_nth_prime st.k
      have hp : p.Prime := isPrimeByList_sound allPrimes_eq hp2 (by omega) hp_chk
      have hpow : 10 ^ (Nat.digits 10 p).length = pow10Digits p :=
        pow10Digits_eq (by omega) hp_lt
      have hX_minFac : (st.C * pow10Digits p + p).minFac = q := by
        apply minFac_eq_of_dvd_and_no_smaller hq (Nat.dvd_of_mod_eq_zero hdvd_mod)
        intro r hr hrq hrdvd
        have hrmem := (hv.bag_spec r hr).mpr (hq_eq ▸ hrq)
        exact PrimeBag.check_sound hv.bag_valid hbag_chk r hrmem (Nat.mod_eq_zero_of_dvd hrdvd)
      have hnext : next st.rev.reverse = p := by
        have hlen_rev : st.rev.reverse.length = st.k := by
          rw [← hv.terms, length_seq]
        have hcand : p ∈ {y | Eligible st.rev.reverse y} := by
          refine ⟨hp, by simpa using hfresh, ?_⟩
          rw [cat_append, hv.value, hpow, hlen_rev, ← hq_eq]
          exact hX_minFac
        unfold next
        apply le_antisymm (csInf_le' hcand) (le_csInf ⟨p, hcand⟩ ?_)
        intro y hy
        by_contra! hy_lt
        obtain ⟨hyp, hynew, hyfac⟩ := hy
        rw [cat_append, hv.value, hlen_rev, ← hq_eq] at hyfac
        exact rejectAll_sound hq hp_lt hrej hy_lt hyp (by simpa using hynew) hyfac
      refine ⟨?_, ?_, PrimeBag.valid_push hv.bag_valid q, ?_, ?_⟩
      · simp [seqList, hv.terms, hnext]
      · simp [List.reverse_cons, cat_append, hv.value, hpow]
      · intro r hr
        rw [PrimeBag.mem_push, hv.bag_spec r hr, lt_nth_prime_succ_iff hr, hq_eq]
      · intro i hi
        dsimp only at hi ⊢
        have hi' : i + 1 < st.remPrimes.length := by simp [hrem]; omega
        have hspec := hv.rem_spec (i + 1) hi'
        have hget : rest[i] = st.remPrimes[i + 1] := by simp [hrem]
        rw [hget, hspec]
        congr 1; omega

private theorem verifyChunk_sound {st : State} {ps ws : List ℕ}
    (hv : Valid st) (hc : verifyChunk st ps ws = true) : Valid (advanceChunk st ps) := by
  unfold verifyChunk at hc
  induction ps generalizing st ws with
  | nil => exact hv
  | cons p ps ih =>
    unfold verifyChunkAux at hc
    cases hstep : verifyStep st p ws with
    | none => simp [hstep] at hc
    | some pair =>
      rcases pair with ⟨st', ws'⟩
      simp only [hstep] at hc
      obtain ⟨rfl, hv'⟩ := verifyStep_sound hv hstep
      exact ih hv' hc

/-! ### Halting check at step 958 -/

private def checkHalt (st : State) : Bool :=
  match st.remPrimes with
  | [] => false
  | q :: _ =>
    1000 ≤ q && q < 10000 && st.C % q == 0 && (st.C * 10000 + q) % 11 == 0 && notMemFast 11 st.rev

private theorem checkHalt_sound {st : State} (hv : Valid st) (hc : checkHalt st = true) :
    ¬ ∃ l : List ℕ, Faithful l ∧ 11 ∈ l := by
  unfold checkHalt at hc
  cases hrem : st.remPrimes with
  | nil => simp [hrem] at hc
  | cons q rest =>
    simp only [hrem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨hq_lo, hq_lt⟩, hdivC⟩, hbad⟩, hmiss_b⟩
    have hmiss : 11 ∉ st.rev := notMemFast_sound hmiss_b
    have hq_eq : q = Nat.nth Nat.Prime st.k := by
      have := hv.rem_spec 0 (by simp [hrem])
      simpa [hrem] using this
    have hq : q.Prime := hq_eq ▸ Nat.prime_nth_prime st.k
    have hpowq : 10 ^ (Nat.digits 10 q).length = 10000 := by
      have hlen : (Nat.digits 10 q).length = Nat.log 10 q + 1 :=
        Nat.length_digits 10 q (by decide) hq.ne_zero
      have hlog : Nat.log 10 q = 3 :=
        (Nat.log_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
      rw [hlen, hlog]
      rfl
    have hno_elig : ¬ ∃ p, Eligible (seqList st.k) p := by
      rintro ⟨p, hp, _, hf⟩
      rw [length_seq, ← hq_eq, hv.terms, cat_append, hv.value] at hf
      have hd : q ∣ st.C * 10 ^ (Nat.digits 10 p).length + p := hf ▸ Nat.minFac_dvd _
      have hdiv := (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdivC) _)).mp hd
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | rfl
      · exact hq.ne_one h1
      · rw [hpowq] at hf
        have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 11) (Nat.dvd_of_mod_eq_zero hbad)
        omega
    have hstop : next (seqList st.k) = 0 := (next_eq_zero_iff_no_eligible _).mpr hno_elig
    have hmiss' : 11 ∉ seqList st.k := by
      rw [hv.terms, List.mem_reverse]
      exact hmiss
    exact faithful_coverage_fails_at hmiss' hstop

/-! ### Data chunks (958 steps split into 16 chunks) -/

private def pChunk0 : List ℕ := [2,7,5,17,127,3,347,37,71,829,89,79,311,271,1103,823,827,7219,149,499,3947,6367,2861,3673,13781,2281,281,229,353,1597,191,1879,2609,10993,19961,4789,383,1093,521,13681,9227,12619,8219,12037,8573,7621,6029,5521,617,5779,15383,5419,22727,73,3167,17047,33863,4153,14771,2371]
private def wChunk0 : List ℕ := [71,61,67,59,53,0,53,67,103,71,71,71,79,71,67,211,199,79,61,163]
private def state0 : State := initState
private def state1 : State := advanceChunk state0 pChunk0
private def pChunk1 : List ℕ := [10301,15439,3491,6091,13487,8641,32999,1741,4073,4759,9623,20959,9431,6961,49529,9871,27281,20269,23447,34429,11243,15601,33713,15349,51461,211,15359,50527,2777,11113,11813,13729,35531,72727,7529,31729,5867,9187,34439,149827,16193,5209,28277,25771,12227,19717,23081,3877,3833,4597,461,15667,32117,55663,107687,25339,14369,53149,131,130069]
private def wChunk1 : List ℕ := [53,0,83,167,103,151,53,0,101,67,113,61,73,97,157,61,59,157,101,53,131,0,61,53,113,73,113,53,149,101,241,101,53,59,53,103,59,163,443,71,101,191,107,131,79,59,67,443,103,607,53,103]
private def state2 : State := advanceChunk state1 pChunk1
private def pChunk2 : List ℕ := [36083,19543,29399,25321,5897,37717,33461,8839,16931,19963,149921,19861,114641,23833,20399,3499,93323,18181,3911,81517,1619,51343,30341,29761,135617,17989,71693,7459,58763,11587,419,47269,55949,126541,153449,45319,78017,87121,178601,28087,23909,1801,31139,221311,108791,3001,113723,17431,211817,77479,106331,167071,67943,266269,13709,51229,54419,365683,22853,17239]
private def wChunk2 : List ℕ := [457,157,479,191,313,61,73,661,193,89,127,73,59,71,239,71,223,241,103,59,181,73,157,53,103,79,89,101,193,79,113,137,107,107,79,53,107,101,61,191,139,149,89,101,131,151,131,97,229,67,83,241,139,83,131,71,79,53,61,79,79,673,61,101,167,101,97,383,59,331,977,71,821,61,149,197,829,211,97,79,107,317]
private def state3 : State := advanceChunk state2 pChunk2
private def pChunk3 : List ℕ := [45779,32941,84809,101977,67289,117973,366683,97579,278063,103291,19979,111187,38273,10459,48299,33343,34337,53731,239429,3571,7229,232129,15287,131251,46997,28513,121061,120103,2909,193603,239171,20773,296027,4657,61703,83023,45083,167119,169859,197389,192029,40189,245981,25243,221159,265957,84737,68767,10331,29017,226901,463963,10691,32707,83273,35407,110051,95773,258737,4783]
private def wChunk3 : List ℕ := [53,79,101,281,191,181,541,53,59,167,73,941,197,53,137,149,383,67,109,211,113,127,353,181,149,73,137,53,683,53,73,107,113,131,389,283,263,293,383,137,73,53,127,97,101,61,163,101,113,79,103,149,1103,61,229,137,53,61,191,479,73,1069,223,349,53,139,0,359,61,199,79,101,127,311,139,131,73,113,1151,101,79,79,73,53,113,59,449,367,269,83,73,199,199,73,137,131,107,421,1033,59,109,73,127,151,269,0,61,83,197,223,53,73,151,61,109,137,109,193,241]
private def state4 : State := advanceChunk state3 pChunk3
private def pChunk4 : List ℕ := [21773,45823,453311,438601,19139,9157,16361,562897,59351,41203,41231,47287,70181,29671,53087,62683,69317,12511,283133,16903,164837,145549,31079,171823,14543,33013,196613,173647,19289,208993,505709,197383,306167,448177,208277,70549,159539,120349,20873,396541,258617,109897,103307,27043,368021,18199,106781,68473,24971,217747,4787,448249,171641,12049,352181,56467,275423,38971,284477,651649]
private def wChunk4 : List ℕ := [59,61,149,439,1283,59,839,113,137,59,509,137,173,97,229,71,0,167,83,149,499,233,197,173,107,877,61,67,157,53,109,101,67,83,71,271,199,53,107,97,227,139,103,71,89,0,59,59,73,311,101,61,157,67,89,127,73,839,317,199,173,53,307,677,1307,211,59,311,131,61,59,59,193,53,83,1487,233,1621,97,107,89,859,1019,89,103,191,73,71,53,101,571,307,53,193,67,79,419,653,59,877,113,0,79,131,173,61,179,113,67,167,61,59,1471,79,53,211,59,139,137,59,691,53,103,1031,101,89,137,97,67,127,79,229,113,59,103,101,359,379,683,271,67,61]
private def state5 : State := advanceChunk state4 pChunk4
private def pChunk5 : List ℕ := [223547,70123,167177,131959,65657,52147,278147,153457,37223,309577,183959,154699,132707,174829,160001,95401,9491,23311,52379,171793,6791,439081,212969,610921,132383,146983,26921,697891,34613,225931,104003,201073,239087,264553,269783,46477,210713,114643,32321,170539,198179,90001,664211,135271,1913,63439,3767,53653,85313,104107,206951,5119,15887,43651,68489,212671,64577,169471,288077,364471]
private def wChunk5 : List ℕ := [53,0,587,191,71,67,89,137,1361,61,233,131,79,53,1163,1531,103,109,79,113,53,0,73,59,79,73,89,103,269,61,103,59,103,449,109,59,61,569,113,71,907,181,97,179,251,61,67,61,353,71,73,53,139,103,61,263,263,67,167,1667,347,191,107,443,103,479,53,71,149,109,149,409,653,797,149,241,67,257,359,181,97,53,71,53,547,59,181,61,113,127,283,61,131,0,167,103,1481,61,149,97,73,113,223,53,73,199,281,59,53,499]
private def state6 : State := advanceChunk state5 pChunk5
private def pChunk6 : List ℕ := [301409,710623,76943,29683,333857,155863,277493,54517,69959,27481,14957,30469,314339,172351,380909,437719,61961,210361,92669,50311,27917,70921,265451,130579,13679,164707,258779,16633,21101,352939,249287,429469,310229,557521,141833,21523,60923,220681,512093,424573,25463,482509,123791,105229,33629,214147,399587,250951,215249,38749,117881,435661,11261,69709,199457,510613,151499,12889,122651,62731]
private def wChunk6 : List ℕ := [241,59,103,587,137,167,727,61,233,241,179,683,67,151,61,83,59,257,67,83,89,73,59,181,337,71,79,227,83,167,163,61,79,67,577,137,61,467,67,163,191,73,101,89,53,73,269,109,211,227,67,89,241,59,79,107,593,199,79,479,431,257,613,109,271,53,229,67,113,83,101,71,293,163,191,127,457,283,211,787,79,89,233,151,401,53,67,79,223,127,97,83,71,97,227,199,227,67,181,179,269,127,2087,101,193,239,191,241,127,139,53,83,89,439,53,79,691]
private def state7 : State := advanceChunk state6 pChunk6
private def pChunk7 : List ℕ := [196871,73693,237467,435997,279551,116707,269561,321169,206519,100333,8951,443941,370133,27673,178223,3709,4133,39829,118343,212209,376469,58921,7817,825577,881147,5839,287099,22027,801293,213589,330899,438169,556607,87649,304517,52189,89561,662401,639713,139501,25373,480499,111731,303817,42701,212293,196187,42841,250031,40519,28619,891643,231809,142297,416387,152953,669401,631291,195761,142057]
private def wChunk7 : List ℕ := [233,223,83,59,2063,101,157,223,379,61,0,653,191,281,83,179,659,929,73,227,443,127,137,53,107,61,179,79,227,0,197,149,613,257,2657,79,59,181,73,101,239,103,61,929,1489,701,433,139,271,167,151,277,73,61,173,149,109,379,151,997,71,103,1163,131,107,59,181,263,271,2131,139,149,149,431,383,103,229,67,61,1783,73,53,79,337,173,229,83,307,113,107,1693,67,211,139,71,167,107,53,79,373,163,197,59,0,127,71,101,137,0,173,103,967,643,53,353,349,229,103,433,379,71,233,73,631,199,1481]
private def state8 : State := advanceChunk state7 pChunk7
private def pChunk8 : List ℕ := [194723,396637,138053,104473,64919,257731,678809,147391,156131,46273,355799,488317,106787,146347,604883,102679,53441,259219,250727,58699,527381,347209,5987,132607,13613,349981,663713,245107,980471,61051,422573,400069,74177,943837,64763,35869,417293,424777,16661,1238521,351257,257401,139121,88423,646637,468691,79697,363277,39821,181609,22433,581683,23981,484951,1318913,272059,835997,54091,956387,1016083]
private def wChunk8 : List ℕ := [103,269,757,61,89,397,73,61,191,199,71,53,83,67,211,409,281,53,61,107,337,67,271,139,223,89,101,1801,101,71,103,643,233,227,59,89,103,277,67,103,97,337,827,107,67,89,53,131,59,83,211,199,59,0,79,73,67,59,173,673,61,73,149,163,109,53,97,439,617,53,719,149,1171,709,2663,229,557,107,83,131,53,313,113,449,191,367,151,71,101,113,61,113,1063,83,569,227,127,103,197,383,163,229,443,269,53,131,163,131,283,277,97,2971,163,71,211,661,401,59,67,727,53,367,293,379,223,1319,103,137,167,59,71,89,151,131,61,67,83,107,499,179,127,1171,467,73,1483,107,167,59,521,71,797,373,229,277,61,271,79]
private def state9 : State := advanceChunk state8 pChunk8
private def pChunk9 : List ℕ := [242789,142237,38891,252457,128831,15901,281921,232963,105701,222127,170141,452083,1115057,434479,285227,8221,275489,264631,312353,169249,296237,686479,3040049,963607,404189,615289,395321,49927,386039,353389,446597,208519,128993,48487,110441,729907,921647,108463,526373,115987,642683,1026229,639299,191119,78437,276961,29573,306253,1441931,157483,54401,1706527,295601,868909,542723,15259,371237,26839,319829,1349533]
private def wChunk9 : List ℕ := [107,127,181,53,67,229,257,523,727,199,631,149,71,569,59,101,439,59,389,1759,97,1699,239,83,379,53,127,151,263,359,191,191,193,173,541,131,61,3541,89,59,593,71,109,167,61,563,827,53,227,89,79,53,113,739,103,191,619,197,107,67,313,379,383,1051,2251,101,223,53,59,2953,107,2063,61,79,1531,61,919,89,71,149,167,191,131,233,317,89,73,107,199,83,137,227,71,241,547,811,149,257,73,53,97,103,107,1063,71,3863,197,83,53,191,137,61,421,641,181,109,821,0,109,491,467,137,83,59,521,101,281,509,233,659,991,163,53,431,67,101,653,107,2129,479,613,107,151,101,67,131,149,409,311,607,937,61]
private def state10 : State := advanceChunk state9 pChunk9
private def pChunk10 : List ℕ := [514841,777097,134681,68791,69809,81853,119099,206179,304631,558109,45569,585847,249947,135277,373301,141181,657323,103657,12917,353911,225263,497113,101741,400657,216509,499423,137387,5101,134699,242731,701819,595801,13043,66523,412901,561703,276587,236143,533633,1159201,202757,258109,1255757,19417,171917,540283,22637,2305909,201401,135559,160403,278347,603833,631471,569249,2126329,329597,237277,131519,191791]
private def wChunk10 : List ℕ := [107,349,83,59,653,97,401,557,167,0,103,977,97,139,131,53,53,113,97,251,53,61,113,97,71,199,127,521,83,233,61,239,83,281,61,911,67,101,53,433,59,53,67,619,179,107,59,211,1409,199,367,227,257,53,107,53,89,101,421,73,73,61,1447,89,113,2437,61,149,163,83,59,101,139,103,131,431,139,83,563,641,97,67,73,59,61,199,379,151,337,281,103,193,211,223,1051,53,139,53,151,59,79,59,67,59,71,109,67,307,293,167,61,83,401,421,127,71,317,103,223,821,67,491,4003,107,673,661,523,283,67,173,547]
private def state11 : State := advanceChunk state10 pChunk10
private def pChunk11 : List ℕ := [13829,3206911,486293,237547,178187,620359,835643,396667,187139,6691,944561,281023,81071,2273431,1111007,1006219,188171,2820373,243839,759193,49943,980071,109397,336499,2824967,1512289,46757,2563969,178781,591673,149417,970903,318077,578041,394409,30091,115019,69403,2598941,89839,58733,2316133,156671,598681,873527,1091581,333023,251473,119291,1227769,56333,453889,1155977,602821,68111,395089,163259,49339,197159,384187]
private def wChunk11 : List ℕ := [107,101,181,97,89,173,59,1381,853,677,137,181,1163,113,89,73,1091,131,577,67,73,3659,53,103,1597,131,271,3259,67,199,4451,359,211,3271,139,61,101,2731,83,53,227,71,0,61,73,67,223,2539,283,389,53,107,193,67,223,67,479,109,4259,239,601,59,461,127,79,83,61,433,197,739,491,113,53,79,269,211,61,137,163,229,113,131,83,257,139,211,223,347,59,89,89,71,109,83,251,79,59,1429,607,1871,193,619,641,113,71,107,67,73,131,61,83,59,61,79,59,211,97,67,71,281,73,1423,691,79,389,1873,151,1669,967,61,4013,727,179,101,157,251,71,157,167,431,61,73,71,449,109,151,229,179,79,83,59,113,839,353,71,197,61,61,761,523,83,149,109,79,53,67,83,149,67,617,283,71,53,733,5039,89,2707,53,113,167,73,59,181,197,1279,67,79,79,67,53,151,173,167,241,163,113,3089,491,53,59,79,173,433,2683]
private def state12 : State := advanceChunk state11 pChunk11
private def pChunk12 : List ℕ := [259907,2155603,363557,92959,871001,854647,1465703,784513,36137,1560037,258521,865069,1001783,335107,280811,481963,697979,824269,602309,309637,1767329,813091,548783,296911,9029,1427821,82493,1168039,774107,824281,500333,106213,521357,848707,254147,995641,672167,234499,113171,5623,277919,1563091,521789,882169,772061,65167,2467337,157669,1958603,404191,49853,55717,2282081,436621,692273,47917,163151,308887,574859,9931]
private def wChunk12 : List ℕ := [2579,67,691,83,89,53,373,227,151,73,257,5333,149,97,239,757,251,211,101,3617,83,293,83,193,1021,137,73,89,563,167,1039,431,67,67,71,131,443,139,5281,83,59,571,877,241,127,53,107,79,61,233,157,97,109,547,563,283,59,73,61,107,0,251,131,59,137,61,1433,101,73,313,233,139,103,719,73,1151,107,73,109,151,1433,1579,149,71,157,223,599,101,67,53,5441,173,181,509,347,71,881,191,241,239,311,97,167,83,79,179,211,53,641,163,139,3931,197,59,239,59,109,239,67,251,233,821,1093,97,71,103,181,167,109,587,59,53,317,1847,881,107,241,71,2473,103,53,389,233,61,127,193,137,349,151,269,71,67,2141,641,83,433,59,61,67,71,167,101,127,103,139,53,1699,89,229,59,149,131,139,3533,541,457,1787,1033,1847,277,181,71,2663,109,313,67,1097,271,67,179,107]
private def state13 : State := advanceChunk state12 pChunk12
private def pChunk13 : List ℕ := [420419,10399,519647,52387,493967,3823,270071,719833,2227361,470539,479771,35617,1338803,34327,78791,22639,1092173,104803,83243,144139,766583,1136983,201731,159721,137153,1486957,276593,675319,2092823,1197571,1414331,327853,38723,1659919,291293,716959,39371,634687,451541,287821,68711,41467,2760773,582643,1792913,347887,242057,829993,1073183,1476511,1254497,114043,284969,2131,627449,544429,1242959,2307763,355463,355951]
private def wChunk13 : List ℕ := [71,79,83,137,269,397,67,67,229,463,101,151,61,73,83,163,59,137,67,379,227,199,257,53,71,163,223,439,107,229,67,71,139,599,73,59,53,167,83,113,1093,419,281,419,157,1987,79,199,73,179,89,71,79,53,163,313,67,131,113,73,241,151,643,97,4397,59,53,149,167,163,379,521,59,83,137,101,401,139,97,73,97,691,167,59,971,751,479,53,109,97,137,151,101,59,79,193,53,109,61,1901,137,523,5167,137,107,1777,521,241,103,1753,53,83,821,131,523,977,79,127,97,71,107,199,751,109,61,911,353,59,71,109,131,109,73,157,173,71,269,2011,107,3011,233,1327,557,941,157,89,347,181,137,89,59,509,499,0,197,439,227,53,109,283,67,839,107,157,61,73,367,3037,53,73,181,1973,251,607,83,6299]
private def state14 : State := advanceChunk state13 pChunk13
private def pChunk14 : List ℕ := [263729,686149,1813547,317269,848849,147739,244943,706987,616643,1372849,128819,330217,204329,4364329,77141,1251667,1356401,601021,2367929,869017,313739,667417,1740173,1716787,1400507,491851,332921,1907317,1512209,661093,1020959,1386193,846389,2379241,604811,1199857,376823,65089,1399589,1386823,1061,139861,308219,38047,193433,420349,910709,27823,223469,139201,860333,253987,1146533,1665067,1863581,233917,647321,2096737,1310681,328891]
private def wChunk14 : List ℕ := [61,199,2861,499,241,1151,149,149,59,83,139,151,479,73,73,733,1091,613,73,61,1163,101,269,443,229,107,61,67,163,937,139,293,151,359,227,947,59,157,401,53,103,113,613,439,271,67,101,347,61,59,59,73,523,97,4423,73,107,59,263,53,241,2777,449,61,821,4099,167,1319,883,59,131,431,1217,919,563,571,1483,67,191,1571,71,457,263,73,61,3529,389,53,257,317,599,827,73,53,509,131,269,59,2357,607,1297,193,61,151,6221,83,439,307,101,67,103,137,131,109,199,97,137,167,1783,61,599,61,73,59,83,179,53,541,541,883,3361,113,73,53,281,191,953,73,71,101,331,397,59,167,71,4217,167,137,109,373,167,239,337,761,79,73,229,89,59,179,229,313,127,257,467,0,1487,163,293,337,239,211,53,0,2339,167,739,353,1787,199,167,1301,641,661,4651,113,1051,97,107,5147,61,79,239,257,523,347,557,59,83,151,149,67,863,61,191,241,383,2423,53,89]
private def state15 : State := advanceChunk state14 pChunk14
private def pChunk15 : List ℕ := [37181,507961,414959,2409217,646883,17923,1416029,138889,1044209,276091,649427,608989,535229,1994119,61871,2919913,706283,1065523,1405319,478039,1195811,1144357,286613,1197739,72269,856519,1503731,33391,198323,172321,5628593,843127,74861,379387,332207,144103,2079293,2117419,516611,1847701,159209,374557,592049,391441,1554863,1195801,258101,964309,1132883,1923409,3214451,376933,891377,4133131,1330229,1707421,206627,661477]
private def wChunk15 : List ℕ := [53,71,109,211,139,257,107,2687,61,73,173,3019,61,211,181,53,223,181,79,113,659,73,193,263,79,1993,71,4703,1613,1399,89,229,397,59,131,127,59,113,79,883,103,1033,139,1181,241,179,997,89,593,599,59,103,101,347,107,797,71,401,349,419,577,1951,5147,67,251,53,67,367,397,457,97,0,1063,643,67,53,61,59,283,107,101,53,0,89,71,1979,419,59,53,359,59,53,53,127,163,313,337,613,1091,97,241,61,523,197,53,149,191,263,827,71,653,1033,67,53,643,313,2447,61,1409,59,89,107,283,1553,443,257,1777,467,113,181,457,131,223,61,73,53,89,271,71,89,61,6661,109,701,83,739,89,2837,1187,127,149,683,719,4243,6823,283,293,127,67,157,79,157,59,179,359,241,857,61,67,1237,59,101,461,109,53,101,67,277,461,61,137,149,79,67,263,73,73,101,2081,61,163,61,131,397,587,131,83,67,109,347,541,149,109,73,1721,61,157,67,443,2687,193,53,59,223,557,5953,131,661,61,137,167,89,701,107,67,61,149,283,547,367,59,59,659,101,163,59]
private def state16 : State := advanceChunk state15 pChunk15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk0_ok : verifyChunk state0 pChunk0 wChunk0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk1_ok : verifyChunk state1 pChunk1 wChunk1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk2_ok : verifyChunk state2 pChunk2 wChunk2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk3_ok : verifyChunk state3 pChunk3 wChunk3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk4_ok : verifyChunk state4 pChunk4 wChunk4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk5_ok : verifyChunk state5 pChunk5 wChunk5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk6_ok : verifyChunk state6 pChunk6 wChunk6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk7_ok : verifyChunk state7 pChunk7 wChunk7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk8_ok : verifyChunk state8 pChunk8 wChunk8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk9_ok : verifyChunk state9 pChunk9 wChunk9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk10_ok : verifyChunk state10 pChunk10 wChunk10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk11_ok : verifyChunk state11 pChunk11 wChunk11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk12_ok : verifyChunk state12 pChunk12 wChunk12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk13_ok : verifyChunk state13 pChunk13 wChunk13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk14_ok : verifyChunk state14 pChunk14 wChunk14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem chunk15_ok : verifyChunk state15 pChunk15 wChunk15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem halt_ok : checkHalt state16 = true := by decide +kernel

end PrimeCatCompact

open PrimeCatCompact OMA.S_oeis_a100759_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100759_c2.main) := by
  intro covers
  have h0 := valid_init
  have h1 := verifyChunk_sound h0 chunk0_ok
  have h2 := verifyChunk_sound h1 chunk1_ok
  have h3 := verifyChunk_sound h2 chunk2_ok
  have h4 := verifyChunk_sound h3 chunk3_ok
  have h5 := verifyChunk_sound h4 chunk4_ok
  have h6 := verifyChunk_sound h5 chunk5_ok
  have h7 := verifyChunk_sound h6 chunk6_ok
  have h8 := verifyChunk_sound h7 chunk7_ok
  have h9 := verifyChunk_sound h8 chunk8_ok
  have h10 := verifyChunk_sound h9 chunk9_ok
  have h11 := verifyChunk_sound h10 chunk10_ok
  have h12 := verifyChunk_sound h11 chunk11_ok
  have h13 := verifyChunk_sound h12 chunk12_ok
  have h14 := verifyChunk_sound h13 chunk13_ok
  have h15 := verifyChunk_sound h14 chunk14_ok
  have h16 := verifyChunk_sound h15 chunk15_ok
  exact checkHalt_sound h16 halt_ok (covers 11 (by norm_num))
