import OMAReductions.R_oeis_a237840_R1_H3_R1_H2_R1_H2_R1

/-!
Zhi-Wei Sun, OEIS A237840, conjecture (ii), restricted to 601 through 1200.
https://oeis.org/A237840

The sieve and bit-count lemmas are adapted from @AmbiguousBazooka's proof
for 301 through 600 (Left to Solve receipt 178276, Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/60612d8aa12a4c94ddb0d8dd79f2e390ae304224/proofs/oeis-a237840.R1.H3.R1.H2.R1.H1.lean

We extend the sieve through 145823 and use 17 stages for compaction and
counting. Nine intervals suffice. For each n we test the largest multiple
of n up to the right endpoint of each interval, starting with the interval
that covers 528 of the 600 inputs. The kernel checks all endpoint counts
and all 600 choices.
-/

namespace A237840SG

open OMA.S_oeis_a237840

private def geomMask (q m : ℕ) : ℕ :=
  ((1 <<< (m * q)) - 1) / ((1 <<< q) - 1)

private def multMask (N q : ℕ) : ℕ :=
  (geomMask q (N / q - 1)) <<< (2 * q)

private def sievePrimes : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379
  ]

private def sieveMask (N : ℕ) : ℕ :=
  sievePrimes.foldl (fun acc q => acc ||| multMask N q) 3

private def primeBits : ℕ :=
  let all := (1 <<< 145824) - 1
  all ^^^ (sieveMask 145823 &&& all)

private def swarMask (w B : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) B

private def swarRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | r + 1, w, x =>
    let m := swarMask w (1 <<< r)
    swarRec r (2 * w) ((x &&& m) + ((x >>> w) &&& m))

private def compactEvenRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | r + 1, w, x =>
    let m := swarMask (2 * w) (1 <<< r)
    compactEvenRec r (2 * w) ((x ||| (x >>> w)) &&& m)

private def compactEven (r y : ℕ) : ℕ :=
  compactEvenRec r 1 (y &&& swarMask 1 (1 <<< r))

private def sgBits : ℕ :=
  primeBits &&& compactEven 17 (primeBits >>> 1)

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

private theorem shiftLeft_one (n : ℕ) : (1 : ℕ) <<< n = 2 ^ n := by
  simp [Nat.shiftLeft_eq]

private theorem geomMask_eq (q m : ℕ) : geomMask q m = (2 ^ (m * q) - 1) / (2 ^ q - 1) := by
  simp [geomMask, shiftLeft_one]

private theorem geomMask_zero (q : ℕ) : geomMask q 0 = 0 := by
  simp [geomMask_eq]

private theorem geomMask_succ {q : ℕ} (hq : 0 < q) (m : ℕ) :
    geomMask q (m + 1) = geomMask q m + 2 ^ (m * q) := by
  rw [geomMask_eq, geomMask_eq]
  have hd_pos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    omega
  have h1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_pow _ 2 (by decide)
  have hnum : 2 ^ ((m + 1) * q) - 1 = (2 ^ (m * q) - 1) + 2 ^ (m * q) * (2 ^ q - 1) := by
    have hexp : 2 ^ ((m + 1) * q) = 2 ^ (m * q) * 2 ^ q := by
      rw [Nat.add_mul, one_mul, pow_add]
    rw [hexp, Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ (m * q) ≤ 2 ^ (m * q) * 2 ^ q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hd_pos]

private theorem geomMask_lt (q m : ℕ) :
    geomMask q m < 2 ^ (m * q) := by
  rw [geomMask_eq]
  have h1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_pow _ 2 (by decide)
  have hle : (2 ^ (m * q) - 1) / (2 ^ q - 1) ≤ 2 ^ (m * q) - 1 := Nat.div_le_self _ _
  omega

private theorem testBit_add_mul_two_pow {a b n k : ℕ} (ha : a < 2 ^ n) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · have hpow : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - k - 1)) := by
      rw [← pow_succ', ← pow_add, show k + (n - k - 1 + 1) = n by omega]
    have hpos : 0 < 2 ^ k := by positivity
    rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have heven : (b * (2 * 2 ^ (n - k - 1))) % 2 = 0 := by
      rw [show b * (2 * 2 ^ (n - k - 1)) = 2 * (b * 2 ^ (n - k - 1)) by ring]
      exact Nat.mul_mod_right 2 _
    rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
  · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by
      rw [← pow_add, show n + (k - n) = k by omega]
    have hpos : 0 < 2 ^ n := by positivity
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_geomMask {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ∀ k : ℕ, (geomMask q m).testBit k = true ↔ k < m * q ∧ q ∣ k := by
  induction m with
  | zero =>
    intro k
    simp [geomMask_zero]
  | succ m ih =>
    intro k
    rw [geomMask_succ hq m]
    have hlt := geomMask_lt q m
    have htb := testBit_add_mul_two_pow (b := 1) hlt (k := k)
    rw [one_mul] at htb
    rw [htb]
    split_ifs with hk
    · rw [ih k]
      constructor
      · intro ⟨_, hd⟩; exact ⟨by nlinarith, hd⟩
      · intro ⟨_, hd⟩; exact ⟨hk, hd⟩
    · have h1 : (1 : ℕ).testBit (k - m * q) = true ↔ k - m * q = 0 := by
        cases hdiff : k - m * q with
        | zero => simp
        | succ d => simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (show 1 < 2 ^ (d + 1) by
            have : 2 ≤ 2 ^ (d + 1) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)]
      rw [h1]
      constructor
      · intro hdiff
        have hkeq : k = m * q := by omega
        subst hkeq
        exact ⟨by nlinarith, dvd_mul_left q m⟩
      · intro ⟨hkl, hd⟩
        obtain ⟨t, ht⟩ := hd
        have h1' : m * q ≤ q * t := by omega
        have h2' : q * t < (m + 1) * q := by omega
        have ht_eq : t = m := by nlinarith
        rw [ht, ht_eq, mul_comm]
        exact Nat.sub_self _

private theorem testBit_foldl_lor (f : ℕ → ℕ) :
    ∀ (L : List ℕ) (init k : ℕ),
      (L.foldl (fun acc q => acc ||| f q) init).testBit k = true ↔
        init.testBit k = true ∨ ∃ q ∈ L, (f q).testBit k = true
  | [], init, k => by simp
  | q :: rest, init, k => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [testBit_foldl_lor f rest (init ||| f q) k, Nat.testBit_or, Bool.or_eq_true]
    tauto

private def sievePrimeCheck (q : ℕ) : Bool :=
  if q ≤ 381 then decide (q.Prime ↔ q ∈ sievePrimes) else true

private theorem sievePrimeCheck_ok : allRange sievePrimeCheck 9 0 = true := by
  decide +kernel

private theorem sievePrimes_spec {q : ℕ} (hq : q ≤ 381) : q.Prime ↔ q ∈ sievePrimes := by
  have h := allRange_spec sievePrimeCheck 9 0 q (by omega) (by omega) sievePrimeCheck_ok
  simpa [sievePrimeCheck, hq] using h

private theorem sievePrimes_mem_le : ∀ q ∈ sievePrimes, q ≤ 381 := by
  decide +kernel

private theorem sievePrimes_mem_prime : ∀ q ∈ sievePrimes, q.Prime := by
  intro q hq
  exact (sievePrimes_spec (sievePrimes_mem_le q hq)).mpr hq

private theorem testBit_sieveMask {k : ℕ} (hk : k ≤ 145823) :
    (sieveMask 145823).testBit k = true ↔ ¬ k.Prime := by
  unfold sieveMask
  rw [testBit_foldl_lor (multMask 145823) sievePrimes 3 k]
  constructor
  · rintro (h3 | ⟨q, hq, hm⟩)
    · have hk2 : k < 2 := by
        by_contra hge
        have hlt3 : (3 : ℕ) < 2 ^ 2 := by decide
        have hge2 : 2 ≤ k := by omega
        have hpow : 3 < 2 ^ k := lt_of_lt_of_le hlt3 (Nat.pow_le_pow_right (by decide) hge2)
        have hfalse : (3 : ℕ).testBit k = false := by
          simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
        rw [hfalse] at h3
        exact Bool.false_ne_true h3
      intro hp
      have := hp.two_le
      omega
    · have hqp : q.Prime := sievePrimes_mem_prime q hq
      have hq2 : 2 ≤ q := hqp.two_le
      unfold multMask at hm
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨h2q, hgm⟩ := hm
      rw [testBit_geomMask (by omega) _ _] at hgm
      obtain ⟨_, hdvd⟩ := hgm
      have hqk : q ∣ k := by
        have hsub : k = (k - 2 * q) + 2 * q := by omega
        rw [hsub]
        exact dvd_add hdvd (dvd_mul_left q 2)
      intro hkp
      rcases hkp.eq_one_or_self_of_dvd q hqk with h1 | hself
      · omega
      · omega
  · intro hnp
    by_cases hk2 : k < 2
    · left
      interval_cases k <;> decide
    · right
      set q := k.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ k := Nat.minFac_dvd k
      have hqsq : q ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have hqle : q ≤ 381 := by nlinarith
      have hqmem : q ∈ sievePrimes := (sievePrimes_spec hqle).mp hqp
      refine ⟨q, hqmem, ?_⟩
      unfold multMask
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hq2 : 2 ≤ q := hqp.two_le
      have h2q : 2 * q ≤ k := by nlinarith
      refine ⟨h2q, ?_⟩
      rw [testBit_geomMask (by omega)]
      obtain ⟨t, ht⟩ := hqdvd
      have ht_ge2 : 2 ≤ t := by nlinarith
      have ht_le : t ≤ 145823 / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hdiff : k - 2 * q = (t - 2) * q := by
        rw [Nat.sub_mul, ht, mul_comm]
      refine ⟨?_, ?_⟩
      · rw [hdiff]
        have : t - 2 < 145823 / q - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      · rw [hdiff]
        exact dvd_mul_left q (t - 2)

private theorem testBit_primeBits {k : ℕ} (hk : k ≤ 145823) :
    primeBits.testBit k = true ↔ k.Prime := by
  unfold primeBits
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
  have hk2 : k < 145824 := by omega
  simp only [hk2, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
  constructor
  · intro hf
    by_contra hnp
    have ht := (testBit_sieveMask hk).mpr hnp
    rw [ht] at hf
    exact Bool.noConfusion hf
  · intro hp
    cases hb : (sieveMask 145823).testBit k with
    | false => rfl
    | true => exact absurd hp ((testBit_sieveMask hk).mp hb)

private theorem testBit_swarMask {w : ℕ} (hw : 0 < w) (B : ℕ) :
    ∀ k : ℕ, (swarMask w B).testBit k = true ↔ k < B * (2 * w) ∧ k % (2 * w) < w := by
  induction B with
  | zero =>
    intro k
    simp [swarMask, geomMask_zero]
  | succ B ih =>
    intro k
    have hstep : swarMask w (B + 1) = swarMask w B + (2 ^ w - 1) * 2 ^ (B * (2 * w)) := by
      unfold swarMask
      rw [shiftLeft_one, geomMask_succ (by omega : 0 < 2 * w) B, mul_add]
    have hlt : swarMask w B < 2 ^ (B * (2 * w)) := by
      unfold swarMask
      rw [shiftLeft_one]
      have hgm : geomMask (2 * w) B * (2 ^ (2 * w) - 1) ≤ 2 ^ (B * (2 * w)) - 1 := by
        rw [geomMask_eq]
        exact Nat.div_mul_le_self _ _
      have hle : 2 ^ w - 1 ≤ 2 ^ (2 * w) - 1 := by
        have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hprod : (2 ^ w - 1) * geomMask (2 * w) B ≤ geomMask (2 * w) B * (2 ^ (2 * w) - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hle
      have h1 : 1 ≤ 2 ^ (B * (2 * w)) := Nat.one_le_pow _ 2 (by decide)
      omega
    rw [hstep, testBit_add_mul_two_pow hlt]
    split_ifs with hk
    · rw [ih k]
      constructor
      · intro ⟨_, hmod⟩; exact ⟨by nlinarith, hmod⟩
      · intro ⟨_, hmod⟩; exact ⟨hk, hmod⟩
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have hB1 : (B + 1) * (2 * w) = B * (2 * w) + 2 * w := by ring
      constructor
      · intro hdiff
        have hlt2 : k < (B + 1) * (2 * w) := by omega
        have hmod : k % (2 * w) = k - B * (2 * w) := by
          have hk_eq : k = (k - B * (2 * w)) + B * (2 * w) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨hlt2, by omega⟩
      · intro ⟨hlt2, hmod⟩
        have hlt_rem : k - B * (2 * w) < 2 * w := by omega
        have hmod_eq : k % (2 * w) = k - B * (2 * w) := by
          have hk_eq : k = (k - B * (2 * w)) + B * (2 * w) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rem]
        omega

private theorem testBit_compactEvenRec (f : ℕ → Bool) :
    ∀ (r w x : ℕ), 0 < w →
      (∀ j < 2 ^ r, ∀ i < 2 * w,
        x.testBit (j * (2 * w) + i) = if i < w then f (j * w + i) else false) →
      ∀ k < 2 ^ r * w, (compactEvenRec r w x).testBit k = f k
  | 0, w, x, _, hx, k, hk => by
    simp only [compactEvenRec, pow_zero, one_mul] at hk ⊢
    have h := hx 0 (by decide) k (by omega)
    simpa [hk] using h
  | r + 1, w, x, hw, hx, k, hk => by
    unfold compactEvenRec
    rw [shiftLeft_one]
    have hnext : ∀ j < 2 ^ r, ∀ i < 2 * (2 * w),
        (((x ||| (x >>> w)) &&& swarMask (2 * w) (2 ^ r)).testBit (j * (2 * (2 * w)) + i)) =
          if i < 2 * w then f (j * (2 * w) + i) else false := by
      intro j hj i hi
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
      set pos := j * (2 * (2 * w)) + i
      have hpos_mod : pos % (2 * (2 * w)) = i := by
        show (j * (2 * (2 * w)) + i) % (2 * (2 * w)) = i
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
      by_cases hi2 : i < 2 * w
      · have hmk : (swarMask (2 * w) (2 ^ r)).testBit pos = true := by
          rw [testBit_swarMask (by omega) (2 ^ r)]
          refine ⟨show j * (2 * (2 * w)) + i < 2 ^ r * (2 * (2 * w)) by nlinarith, by omega⟩
        rw [hmk, Bool.and_true, if_pos hi2]
        by_cases hi1 : i < w
        · have h1 : x.testBit pos = f (j * (2 * w) + i) := by
            have h := hx (2 * j) (by rw [pow_succ']; omega) i (by omega)
            rw [if_pos hi1] at h
            convert h using 2 <;> ring
          have h2 : x.testBit (w + pos) = false := by
            have h := hx (2 * j) (by rw [pow_succ']; omega) (w + i) (by omega)
            rw [if_neg (by omega)] at h
            convert h using 2; ring
          rw [h1, h2, Bool.or_false]
        · have h1 : x.testBit pos = false := by
            have h := hx (2 * j) (by rw [pow_succ']; omega) i (by omega)
            rw [if_neg hi1] at h
            convert h using 2; ring
          have h2 : x.testBit (w + pos) = f (j * (2 * w) + i) := by
            have h := hx (2 * j + 1) (by rw [pow_succ']; omega) (i - w) (by omega)
            rw [if_pos (by omega)] at h
            have hiw : i = w + (i - w) := by omega
            have heq1 : w + pos = (2 * j + 1) * (2 * w) + (i - w) := by
              dsimp only [pos]; conv_lhs => rw [hiw]
              ring
            have heq2 : j * (2 * w) + i = (2 * j + 1) * w + (i - w) := by
              conv_lhs => rw [hiw]
              ring
            rw [heq1, heq2]; exact h
          rw [h1, h2, Bool.false_or]
      · have hmk : (swarMask (2 * w) (2 ^ r)).testBit pos = false := by
          cases hb : (swarMask (2 * w) (2 ^ r)).testBit pos with
          | false => rfl
          | true =>
            exfalso
            have h := (testBit_swarMask (by omega) (2 ^ r) pos).mp hb
            omega
        rw [hmk, Bool.and_false, if_neg hi2]
    have hk' : k < 2 ^ r * (2 * w) := by
      rw [pow_succ'] at hk; nlinarith
    exact testBit_compactEvenRec f r (2 * w) _ (by omega) hnext k hk'

private theorem testBit_compactEven (r y : ℕ) {k : ℕ} (hk : k < 2 ^ r) :
    (compactEven r y).testBit k = y.testBit (2 * k) := by
  unfold compactEven
  rw [shiftLeft_one]
  apply testBit_compactEvenRec (fun m => y.testBit (2 * m)) r 1 _ (by decide)
  · intro j hj i hi
    rw [Nat.testBit_and]
    have hmod : (j * (2 * 1) + i) % (2 * 1) = i := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    by_cases hi1 : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      have hmk : (swarMask 1 (2 ^ r)).testBit (j * (2 * 1) + 0) = true := by
        rw [testBit_swarMask (by decide) (2 ^ r)]
        exact ⟨by omega, by omega⟩
      rw [hmk, Bool.and_true, if_pos (by decide)]
      congr 1; ring
    · have hmk : (swarMask 1 (2 ^ r)).testBit (j * (2 * 1) + i) = false := by
        cases hb : (swarMask 1 (2 ^ r)).testBit (j * (2 * 1) + i) with
        | false => rfl
        | true =>
          exfalso
          have h := (testBit_swarMask (by decide) (2 ^ r) _).mp hb
          omega
      rw [hmk, Bool.and_false, if_neg hi1]
  · simpa using hk

private theorem testBit_sgBits_and {M p : ℕ} (hM : M ≤ 72911) :
    (sgBits &&& ((1 <<< (M + 1)) - 1)).testBit p = true ↔ p ≤ M ∧ p.Prime ∧ (2 * p + 1).Prime := by
  unfold sgBits
  rw [Nat.testBit_and, Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
  by_cases hp : p ≤ M
  · have hp1 : p < M + 1 := by omega
    have hp2 : p < 2 ^ 17 := by omega
    rw [decide_eq_true hp1, Bool.and_true, testBit_compactEven 17 (primeBits >>> 1) hp2,
      Nat.testBit_shiftRight, Bool.and_eq_true]
    rw [show 1 + 2 * p = 2 * p + 1 by omega]
    rw [testBit_primeBits (by omega), testBit_primeBits (by omega)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hp, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  · have hp1 : ¬ (p < M + 1) := by omega
    simp [hp1, hp]

private def chunk (x w j : ℕ) : ℕ := (x / 2 ^ (j * w)) % 2 ^ w

private def chunkSum (x w : ℕ) : ℕ → ℕ
  | 0 => 0
  | B + 1 => chunkSum x w B + chunk x w B

private theorem testBit_chunk (x w j i : ℕ) :
    (chunk x w j).testBit i = (decide (i < w) && x.testBit (j * w + i)) := by
  unfold chunk
  rw [Nat.testBit_mod_two_pow]
  congr 1
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_add]

private theorem add_div_pow_eq_of_no_carry {a b Q : ℕ} (hQ : 0 < Q)
    (hnc : ∀ j : ℕ, (a / Q ^ j) % Q + (b / Q ^ j) % Q < Q) :
    ∀ j : ℕ, (a + b) / Q ^ j = a / Q ^ j + b / Q ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := add_div_pow_eq_of_no_carry hQ hnc j
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set u := a / Q ^ j
    set v := b / Q ^ j
    have hu : u = Q * (u / Q) + u % Q := (Nat.div_add_mod u Q).symm
    have hv : v = Q * (v / Q) + v % Q := (Nat.div_add_mod v Q).symm
    have hrem : u % Q + v % Q < Q := hnc j
    have hsum : u + v = (u % Q + v % Q) + Q * (u / Q + v / Q) := by linarith
    rw [hsum, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hrem, Nat.zero_add]

private theorem chunk_add_of_no_carry {a b W : ℕ}
    (hnc : ∀ j : ℕ, chunk a W j + chunk b W j < 2 ^ W) (j : ℕ) :
    chunk (a + b) W j = chunk a W j + chunk b W j := by
  have hQ : 0 < 2 ^ W := by positivity
  have hpow : ∀ t : ℕ, 2 ^ (t * W) = (2 ^ W) ^ t := fun t => by rw [mul_comm, pow_mul]
  have hnc' : ∀ t : ℕ, (a / (2 ^ W) ^ t) % 2 ^ W + (b / (2 ^ W) ^ t) % 2 ^ W < 2 ^ W := by
    intro t
    have := hnc t
    unfold chunk at this
    rwa [hpow t] at this
  have hdiv := add_div_pow_eq_of_no_carry hQ hnc' j
  unfold chunk
  rw [hpow j, hdiv, Nat.add_mod, Nat.mod_eq_of_lt (hnc' j)]

private theorem chunk_land_swarMask {x w B j : ℕ} (hw : 0 < w) (hj : j < B) :
    chunk (x &&& swarMask w B) (2 * w) j = chunk x w (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_chunk, testBit_chunk, Nat.testBit_and]
  by_cases hi : i < w
  · have hi2 : i < 2 * w := by omega
    simp only [hi, hi2, decide_true, Bool.true_and]
    have hmk : (swarMask w B).testBit (j * (2 * w) + i) = true := by
      rw [testBit_swarMask hw B]
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi2]
      exact hi
    rw [hmk, Bool.and_true]
    congr 1; ring
  · simp only [hi, decide_false, Bool.false_and]
    by_cases hi2 : i < 2 * w
    · simp only [hi2, decide_true, Bool.true_and]
      have hmk : (swarMask w B).testBit (j * (2 * w) + i) = false := by
        cases hb : (swarMask w B).testBit (j * (2 * w) + i) with
        | false => rfl
        | true =>
          exfalso
          have h := (testBit_swarMask hw B _).mp hb
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi2] at h
          omega
      rw [hmk, Bool.and_false]
    · simp [hi2]

private theorem chunk_shiftRight_land_swarMask {x w B j : ℕ} (hw : 0 < w) (hj : j < B) :
    chunk ((x >>> w) &&& swarMask w B) (2 * w) j = chunk x w (2 * j + 1) := by
  rw [chunk_land_swarMask hw hj]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_chunk, testBit_chunk, Nat.testBit_shiftRight]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    congr 1; ring
  · simp [hi]

private theorem land_swarMask_lt {x w B : ℕ} (hw : 0 < w) :
    x &&& swarMask w B < 2 ^ (B * (2 * w)) := by
  have hmk : swarMask w B < 2 ^ (B * (2 * w)) := by
    unfold swarMask
    rw [shiftLeft_one]
    have hgm : geomMask (2 * w) B * (2 ^ (2 * w) - 1) ≤ 2 ^ (B * (2 * w)) - 1 := by
      rw [geomMask_eq]; exact Nat.div_mul_le_self _ _
    have hle : 2 ^ w - 1 ≤ 2 ^ (2 * w) - 1 := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hprod : (2 ^ w - 1) * geomMask (2 * w) B ≤ geomMask (2 * w) B * (2 ^ (2 * w) - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hle
    have h1 : 1 ≤ 2 ^ (B * (2 * w)) := Nat.one_le_pow _ 2 (by decide)
    omega
  exact lt_of_le_of_lt Nat.and_le_right hmk

private theorem chunkSum_pair {x y w : ℕ} : ∀ B : ℕ,
    (∀ j < B, chunk y (2 * w) j = chunk x w (2 * j) + chunk x w (2 * j + 1)) →
    chunkSum y (2 * w) B = chunkSum x w (2 * B)
  | 0, _ => rfl
  | B + 1, h => by
    have ih := chunkSum_pair B (fun j hj => h j (by omega))
    simp only [chunkSum, ih, h B (by omega)]
    have h2 : 2 * (B + 1) = 2 * B + 1 + 1 := by omega
    rw [h2, chunkSum, chunkSum]
    omega

private theorem swarRec_eq : ∀ (r w x : ℕ), 0 < w →
    x < 2 ^ (2 ^ r * w) →
    (∀ j < 2 ^ r, chunk x w j ≤ w) →
    swarRec r w x = chunkSum x w (2 ^ r)
  | 0, w, x, _, hx, _ => by
    simp only [swarRec, pow_zero, one_mul, chunkSum, chunk, zero_mul, pow_zero, Nat.div_one,
      Nat.zero_add] at hx ⊢
    exact (Nat.mod_eq_of_lt hx).symm
  | r + 1, w, x, hw, hx, hbound => by
    unfold swarRec
    rw [shiftLeft_one]
    set B := 2 ^ r
    set a := x &&& swarMask w B
    set b := (x >>> w) &&& swarMask w B
    have ha_lt : a < 2 ^ (B * (2 * w)) := land_swarMask_lt hw
    have hb_lt : b < 2 ^ (B * (2 * w)) := land_swarMask_lt hw
    have hnc : ∀ j : ℕ, chunk a (2 * w) j + chunk b (2 * w) j < 2 ^ (2 * w) := by
      intro j
      by_cases hj : j < B
      · rw [chunk_land_swarMask hw hj, chunk_shiftRight_land_swarMask hw hj]
        have h1 : chunk x w (2 * j) ≤ w := hbound (2 * j) (by rw [pow_succ']; omega)
        have h2 : chunk x w (2 * j + 1) ≤ w := hbound (2 * j + 1) (by rw [pow_succ']; omega)
        have hlt : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
        omega
      · have ha0 : chunk a (2 * w) j = 0 := by
          unfold chunk
          have hpow : 2 ^ (B * (2 * w)) ≤ 2 ^ (j * (2 * w)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha_lt hpow)]; simp
        have hb0 : chunk b (2 * w) j = 0 := by
          unfold chunk
          have hpow : 2 ^ (B * (2 * w)) ≤ 2 ^ (j * (2 * w)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb_lt hpow)]; simp
        rw [ha0, hb0]; positivity
    have hchunk : ∀ j < B, chunk (a + b) (2 * w) j = chunk x w (2 * j) + chunk x w (2 * j + 1) := by
      intro j hj
      rw [chunk_add_of_no_carry hnc j, chunk_land_swarMask hw hj, chunk_shiftRight_land_swarMask hw hj]
    have hab_bound : ∀ j < B, chunk (a + b) (2 * w) j ≤ 2 * w := by
      intro j hj
      rw [hchunk j hj]
      have h1 : chunk x w (2 * j) ≤ w := hbound (2 * j) (by rw [pow_succ']; omega)
      have h2 : chunk x w (2 * j + 1) ≤ w := hbound (2 * j + 1) (by rw [pow_succ']; omega)
      omega
    have hab_lt : a + b < 2 ^ (B * (2 * w)) := by
      have hQ : 0 < 2 ^ (2 * w) := by positivity
      have hpow : ∀ t : ℕ, 2 ^ (t * (2 * w)) = (2 ^ (2 * w)) ^ t := fun t => by rw [mul_comm, pow_mul]
      have hnc' : ∀ t : ℕ, (a / (2 ^ (2 * w)) ^ t) % 2 ^ (2 * w) +
          (b / (2 ^ (2 * w)) ^ t) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
        intro t; have := hnc t; unfold chunk at this; rwa [hpow t] at this
      have hdiv0 : (a + b) / (2 ^ (2 * w)) ^ B = 0 := by
        rw [add_div_pow_eq_of_no_carry hQ hnc' B, ← hpow B,
          Nat.div_eq_of_lt ha_lt, Nat.div_eq_of_lt hb_lt]
      rw [hpow B]
      by_contra hge
      have hge' : (2 ^ (2 * w)) ^ B ≤ a + b := by omega
      have hpos : 0 < (a + b) / (2 ^ (2 * w)) ^ B :=
        Nat.div_pos hge' (by positivity)
      omega
    rw [swarRec_eq r (2 * w) (a + b) (by omega) hab_lt hab_bound]
    rw [chunkSum_pair B hchunk]
    congr 1; rw [pow_succ']

private theorem chunkSum_one_eq_count (x : ℕ) : ∀ n : ℕ,
    chunkSum x 1 n = Nat.count (fun k => x.testBit k = true) n
  | 0 => rfl
  | n + 1 => by
    rw [chunkSum, chunkSum_one_eq_count x n, Nat.count_succ]
    congr 1
    unfold chunk
    rw [mul_one, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : (x / 2 ^ n) % 2 = 1
    · simp [h]
    · simp [h]; omega

private theorem count_eq_card_filter (P : ℕ → Prop) [DecidablePred P] :
    ∀ N : ℕ, Nat.count P N = ((Finset.range N).filter P).card
  | 0 => by simp
  | N + 1 => by
    rw [Nat.count_succ, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), count_eq_card_filter P N]
    · exact count_eq_card_filter P N

private theorem count_eq_sgCount {X M N x : ℕ} (hX1 : 1 ≤ X) (hM : M = (X - 1) / 2)
    (hMlt : M + 1 ≤ N)
    (hx : ∀ p : ℕ, x.testBit p = true ↔ p ≤ M ∧ p.Prime ∧ (2 * p + 1).Prime) :
    sgCount X = Nat.count (fun k => x.testBit k = true) N := by
  rw [count_eq_card_filter]
  unfold sgCount
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [hx p]
  constructor
  · rintro ⟨_, hp1, hp2, hle⟩
    exact ⟨by omega, by omega, hp1, hp2⟩
  · rintro ⟨_, hle, hp1, hp2⟩
    exact ⟨by omega, hp1, hp2, by omega⟩

private theorem sgCount_eq_swar {X : ℕ} (hX1 : 1 ≤ X) (hX : X ≤ 145823) :
    sgCount X = swarRec 17 1 (sgBits &&& ((1 <<< ((X - 1) / 2 + 1)) - 1)) := by
  set M := (X - 1) / 2
  have hM : M ≤ 72911 := by omega
  have hx_lt : sgBits &&& ((1 <<< (M + 1)) - 1) < 2 ^ (2 ^ 17 * 1) := by
    have h1 : sgBits &&& ((1 <<< (M + 1)) - 1) ≤ (1 <<< (M + 1)) - 1 := Nat.and_le_right
    rw [shiftLeft_one] at h1 ⊢
    have h2 : 2 ^ (M + 1) ≤ 2 ^ (2 ^ 17 * 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hx_bound : ∀ j < 2 ^ 17, chunk (sgBits &&& ((1 <<< (M + 1)) - 1)) 1 j ≤ 1 := by
    intro j _
    unfold chunk
    have : ((sgBits &&& ((1 <<< (M + 1)) - 1)) / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [swarRec_eq 17 1 _ (by decide) hx_lt hx_bound, chunkSum_one_eq_count]
  exact count_eq_sgCount hX1 rfl (by omega) (fun p => testBit_sgBits_and hM)

private theorem sgCount_mono {a b : ℕ} (hab : a ≤ b) : sgCount a ≤ sgCount b := by
  unfold sgCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2.1, hp.2.2.1, by omega⟩

-- Each triple is (square root, left endpoint, right endpoint).
private def bands : List (ℕ × ℕ × ℕ) :=
  [(30, 145007, 145822), (29, 132383, 132862), (17, 33863, 34318),
   (28, 121019, 121378), (24, 82487, 82762), (15, 24239, 24406),
   (27, 111467, 111598), (21, 58727, 58906), (10, 7727, 7822)]

private def validBand (e : ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2.1 ∧ e.2.2 ≤ 145823 ∧
    swarRec 17 1 (sgBits &&& ((1 <<< ((e.2.1 - 1) / 2 + 1)) - 1)) = e.1 * e.1 ∧
    swarRec 17 1 (sgBits &&& ((1 <<< ((e.2.2 - 1) / 2 + 1)) - 1)) = e.1 * e.1)

private theorem bands_ok : bands.all validBand = true := by
  decide +kernel

private def fits (n : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let k := e.2.2 / n
  decide (1 ≤ k ∧ k ≤ n ∧ e.2.1 ≤ k * n ∧ k * n ≤ e.2.2)

private def covered (n : ℕ) : Bool := if n ≤ 1200 then bands.any (fits n) else true

private theorem covered_ok : allRange covered 10 601 = true := by
  decide +kernel

end A237840SG

open A237840SG in
theorem OMA.solution : OMA.R_oeis_a237840_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hw := allRange_spec covered 10 601 n (by omega) (by omega) covered_ok
  rw [covered, if_pos hhi] at hw
  obtain ⟨e, he, hf⟩ := List.any_eq_true.mp hw
  have hb := List.all_eq_true.mp bands_ok e he
  simp only [fits, validBand, decide_eq_true_eq] at hf hb
  obtain ⟨hk1, hkn, hl, hr⟩ := hf
  obtain ⟨hlo1, hhi1, hslo, hshi⟩ := hb
  have hleft : OMA.S_oeis_a237840.sgCount e.2.1 = e.1 * e.1 := by
    rw [sgCount_eq_swar hlo1 (by omega)]
    exact hslo
  have hright : OMA.S_oeis_a237840.sgCount e.2.2 = e.1 * e.1 := by
    rw [sgCount_eq_swar (by omega) hhi1]
    exact hshi
  refine ⟨e.2.2 / n, hk1, hkn, e.1, le_antisymm ?_ ?_⟩
  · exact (sgCount_mono hr).trans hright.le
  · exact hleft.ge.trans (sgCount_mono hl)
