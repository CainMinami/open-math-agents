import OMAReductions.R_oeis_a235934_R1_H2_R1_H2_R1

/-!
# A235934, a witness for 300 < N ≤ 600

Source: https://github.com/lefttosolve2/open-math-agents/pull/367759
The odd-prime sieve, geometric masks, and SWAR lemmas below are adapted
from the Apache-2.0 proof of the earlier step in this repository,
proofs/oeis-a235934.R1.H2.R1.H1.lean (Git blob e7040f8d3c706a5717e58b4dc34ceffa3c1dd890).
Changes here include computing the mask directly from the union of composite
progressions, proving its covering and exclusion properties symbolically,
raising the sieve bounds and lane counts, and a reusable rank test.

The witness 1777 is listed at https://oeis.org/A235934. We certify the ranks
1777, 13451, 131941 of 15227, 145391, 1754609 respectively and the primality
of all four entries in 1777 → 13451 → 131941 → 1622669.
-/

namespace OMA.S_oeis_a235934_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a235934

private def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    if n = 0 then 1
    else
      let h := pow2Aux f (n / 2)
      if n % 2 = 0 then h * h else 2 * h * h

private def pow2 (n : ℕ) : ℕ := pow2Aux 20 n

private lemma pow2Aux_eq : ∀ f n, n < 2 ^ f → pow2Aux f n = 2 ^ n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, n, hn => by
    unfold pow2Aux
    split_ifs with h0 he
    · subst h0; rfl
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn; omega
      rw [pow2Aux_eq f (n / 2) hhalf, mul_assoc, ← pow_add, ← pow_succ']
      congr 1; omega

private lemma pow2_eq {n : ℕ} (hn : n < 1048576) : pow2 n = 2 ^ n :=
  pow2Aux_eq 20 n (by norm_num; exact hn)

private lemma testBit_add_mul_two_pow (a b p i : ℕ) (ha : a < 2 ^ p) :
    (a + 2 ^ p * b).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hi
  · have hsub : p = (p - i) + i := by omega
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = a / 2 ^ i + 2 ^ (p - i) * b := by
      rw [hsub, pow_add, mul_right_comm, mul_comm (2 ^ (p - i)) b]
      have hpos : 0 < 2 ^ i := by positivity
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_sub_cancel, mul_comm b]
    rw [hdiv]
    have h2 : 2 ∣ 2 ^ (p - i) := dvd_pow_self 2 (by omega)
    have hmod : (a / 2 ^ i + 2 ^ (p - i) * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2, zero_mul, Nat.zero_mod, add_zero,
        Nat.mod_mod]
    simp [hmod]
  · have hsub : i = p + (i - p) := by omega
    have hpos_p : 0 < 2 ^ p := by positivity
    have hdiv : (a + 2 ^ p * b) / 2 ^ i = b / 2 ^ (i - p) := by
      rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_p,
        Nat.div_eq_of_lt ha, zero_add, Nat.add_sub_cancel_left]
    simp [hdiv]

private def geom (p k : ℕ) : ℕ := (pow2 (k * p) - 1) / (pow2 p - 1)

private def geomRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * geomRec p k

private lemma geomRec_mul (p : ℕ) : ∀ k, geomRec p k * (2 ^ p - 1) = 2 ^ (k * p) - 1
  | 0 => by simp [geomRec]
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    simp only [geomRec]
    rw [add_mul, one_mul, mul_assoc, geomRec_mul p k]
    have hmul : 2 ^ p * (2 ^ (k * p) - 1) = 2 ^ (k * p + p) - 2 ^ p := by
      rw [Nat.mul_sub, mul_one, ← pow_add, add_comm p (k * p)]
    rw [hmul, add_mul, one_mul]
    have h3 : 2 ^ p ≤ 2 ^ (k * p + p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma geom_eq_geomRec {p k : ℕ} (hp : 0 < p) (hpB : p < 1048576) (hkpB : k * p < 1048576) :
    geom p k = geomRec p k := by
  unfold geom
  rw [pow2_eq hkpB, pow2_eq hpB, ← geomRec_mul p k]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  exact Nat.mul_div_cancel _ hpos

private lemma testBit_geomRec {p : ℕ} (hp : 0 < p) :
    ∀ k i, (geomRec p k).testBit i = decide (p ∣ i ∧ i < k * p)
  | 0, i => by simp [geomRec]
  | k + 1, i => by
    simp only [geomRec]
    have h1 : (1 : ℕ) < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [testBit_add_mul_two_pow 1 (geomRec p k) p i h1]
    split_ifs with hi
    · have hbit1 : (1 : ℕ).testBit i = decide (i = 0) := by
        cases i with
        | zero => rfl
        | succ n =>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
          rw [Nat.div_eq_of_lt this]
      rw [hbit1]
      simp only [decide_eq_decide]
      constructor
      · intro h0; subst h0; exact ⟨dvd_zero p, by positivity⟩
      · rintro ⟨hd, _⟩
        by_contra h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
        omega
    · rw [testBit_geomRec hp k (i - p)]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · have : i = (i - p) + p := by omega
          rw [this]; exact Nat.dvd_add hd (dvd_refl p)
        · rw [add_mul, one_mul]; omega
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, ?_⟩
        · exact (Nat.dvd_sub_iff_left (by omega) (dvd_refl p)).mpr hd
        · rw [add_mul, one_mul] at hlt; omega

private lemma testBit_mul_geomRec {w : ℕ} (hw : 0 < w) :
    ∀ m t, ((2 ^ w - 1) * geomRec (2 * w) m).testBit t =
      decide (t % (2 * w) < w ∧ t < m * (2 * w))
  | 0, t => by simp [geomRec]
  | m + 1, t => by
    simp only [geomRec]
    have hmul : (2 ^ w - 1) * (1 + 2 ^ (2 * w) * geomRec (2 * w) m) =
        (2 ^ w - 1) + 2 ^ (2 * w) * ((2 ^ w - 1) * geomRec (2 * w) m) := by ring
    rw [hmul]
    have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    rw [testBit_add_mul_two_pow (2 ^ w - 1) ((2 ^ w - 1) * geomRec (2 * w) m) (2 * w) t hlt]
    split_ifs with ht
    · rw [Nat.testBit_two_pow_sub_one]
      simp [Nat.mod_eq_of_lt ht]
      have : t < 2 * w := ht
      have : 2 * w ≤ (m + 1) * (2 * w) := by
        rw [add_mul, one_mul]; omega
      omega
    · rw [testBit_mul_geomRec hw m (t - 2 * w)]
      simp only [decide_eq_decide]
      have hmod : (t - 2 * w) % (2 * w) = t % (2 * w) := by
        calc (t - 2 * w) % (2 * w)
            = ((t - 2 * w) + 2 * w) % (2 * w) := (Nat.add_mod_right _ _).symm
          _ = t % (2 * w) := by rw [Nat.sub_add_cancel (by omega)]
      rw [hmod]
      constructor
      · rintro ⟨hm, hl⟩; exact ⟨hm, by rw [add_mul, one_mul]; omega⟩
      · rintro ⟨hm, hl⟩; exact ⟨hm, by rw [add_mul, one_mul] at hl; omega⟩

private def L : ℕ := 877304

private def oddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321]

private lemma oddPrimes_props : ∀ p ∈ oddPrimes, 3 ≤ p ∧ p ≤ 1324 ∧ p % 2 = 1 := by
  decide +kernel

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then f lo
    else
      let h := len / 2
      allRange f fuel lo h && allRange f fuel (lo + h) (len - h)

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → allRange f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, hlen, hall, x, hlo, hhi => by
    have hle1 : len ≤ 1 := by simpa using hlen
    unfold allRange at hall
    split_ifs at hall with h0
    · omega
    · have hx : x = lo := by omega
      subst hx; exact hall
  | fuel + 1, lo, len, hlen, hall, x, hlo, hhi => by
    unfold allRange at hall
    split_ifs at hall with h0 h1
    · omega
    · have : x = lo := by omega
      subst this; exact hall
    · rw [Bool.and_eq_true] at hall
      have hpow : len ≤ 2 * 2 ^ fuel := by rw [pow_succ'] at hlen; exact hlen
      have hh1 : len / 2 ≤ 2 ^ fuel := by omega
      have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
      by_cases hx : x < lo + len / 2
      · exact allRange_spec f fuel lo (len / 2) hh1 hall.1 x hlo hx
      · exact allRange_spec f fuel (lo + len / 2) (len - len / 2) hh2 hall.2 x (by omega) (by omega)

private def isPrimeBool (q : ℕ) : Bool :=
  (2 ≤ q) && allRange (fun d => d * d > q || q % d != 0) 6 2 35

private lemma isPrimeBool_of_prime {q : ℕ} (hq : q.Prime) (hqB : q < 1325) : isPrimeBool q = true := by
  have hall : allRange (fun d => d * d > q || q % d != 0) 6 2 35 = true := by
    by_contra hnot
    -- prove contrapositive: if some d in [2, 36] divides q with d*d <= q, contradiction
    have aux : ∀ fuel lo len,
        (∀ d, lo ≤ d → d < lo + len → (d * d > q || q % d != 0) = true) →
        allRange (fun d => d * d > q || q % d != 0) fuel lo len = true := by
      intro fuel
      induction fuel with
      | zero =>
        intro lo len hd
        unfold allRange; split_ifs with h0
        · rfl
        · exact hd lo le_rfl (by omega)
      | succ fuel ih =>
        intro lo len hd
        unfold allRange; split_ifs with h0 h1
        · rfl
        · exact hd lo le_rfl (by omega)
        · rw [Bool.and_eq_true]
          exact ⟨ih lo (len / 2) (fun d h1 h2 => hd d h1 (by omega)),
                 ih (lo + len / 2) (len - len / 2) (fun d h1 h2 => hd d (by omega) (by omega))⟩
    apply hnot
    apply aux
    intro d hd2 hd20
    by_cases hsq : d * d > q
    · simp [hsq]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      right
      intro hmod
      have hdiv : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
      rcases hq.eq_one_or_self_of_dvd d hdiv with h1 | hs
      · omega
      · subst hs; nlinarith [hq.two_le]
  unfold isPrimeBool
  simp [hq.two_le, hall]

private def inListBool (xs : List ℕ) (q : ℕ) : Bool := xs.any (fun x => x == q)

private lemma oddPrimes_complete : ∀ q < 1325, Nat.Prime q → q = 2 ∨ q ∈ oddPrimes := by
  have h : allRange (fun q => !isPrimeBool q || (q == 2) || inListBool oddPrimes q) 11 0 1325 = true := by
    decide +kernel
  intro q hq hp
  have h1 := allRange_spec _ 11 0 1325 (by norm_num) h q (Nat.zero_le q) (by omega)
  have hpb := isPrimeBool_of_prime hp hq
  rw [hpb] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h2 | hin
  · exact Or.inl h2
  · right
    unfold inListBool at hin
    rw [List.any_eq_true] at hin
    rcases hin with ⟨x, hx, hxq⟩
    exact beq_iff_eq.mp hxq ▸ hx

private def compMask (p : ℕ) : ℕ :=
  let r := (3 * p - 1) / 2
  let k := (L - r + p - 1) / p
  geom p k <<< r

private lemma testBit_compMask {p i : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hpB : p ≤ 1324) (hi : i < L) :
    (compMask p).testBit i = decide (p ∣ 2 * i + 1 ∧ p < 2 * i + 1) := by
  unfold compMask
  set r := (3 * p - 1) / 2
  set k := (L - r + p - 1) / p
  have h2r : 2 * r + 1 = 3 * p := by omega
  have hrB : r ≤ 1986 := by omega
  have hcov : L ≤ r + k * p := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    have hmod : (L - r + p - 1) % p < p := Nat.mod_lt _ (by omega)
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    omega
  have hkpB : k * p < 1048576 := by
    have hdiv := Nat.div_add_mod (L - r + p - 1) p
    rw [mul_comm] at hdiv
    change k * p + (L - r + p - 1) % p = L - r + p - 1 at hdiv
    have : k * p ≤ L - r + p - 1 := by omega
    simp only [L] at this ⊢
    omega
  rw [Nat.testBit_shiftLeft]
  by_cases hri : r ≤ i
  · have hge : (decide (i ≥ r)) = true := decide_eq_true hri
    rw [hge, Bool.true_and]
    rw [show (L - r + p - 1) / p = k from rfl]
    rw [geom_eq_geomRec (by omega) (by omega) hkpB, testBit_geomRec (by omega)]
    simp only [decide_eq_decide]
    have hlt : i - r < k * p := by omega
    have hgt : p < 2 * i + 1 := by omega
    have hcop : Nat.Coprime p 2 := by
      exact (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hodd)
    have hrewrite : 2 * i + 1 = 3 * p + 2 * (i - r) := by omega
    constructor
    · rintro ⟨hd, _⟩
      refine ⟨?_, hgt⟩
      rw [hrewrite]
      exact Nat.dvd_add (dvd_mul_left p 3) (dvd_mul_of_dvd_right hd 2)
    · rintro ⟨hd, _⟩
      refine ⟨?_, hlt⟩
      rw [hrewrite] at hd
      have hd2 : p ∣ 2 * (i - r) := (Nat.dvd_add_right (dvd_mul_left p 3)).mp hd
      exact hcop.dvd_of_dvd_mul_left hd2
  · have hlt : i < r := by omega
    simp only [decide_eq_false (by omega : ¬ r ≤ i), Bool.false_and]
    symm
    simp only [decide_eq_false_iff_not]
    rintro ⟨hd, hgt⟩
    rcases hd with ⟨q, hq⟩
    have hq1 : 1 < q := by nlinarith
    have hq3 : q < 3 := by nlinarith
    have hq2 : q = 2 := by omega
    subst hq2
    omega

private def allCover : ℕ := oddPrimes.foldl (fun acc p => acc ||| compMask p) 0

/-- Derive the prime mask inside the kernel, without storing an 877304-bit literal. -/
private def M : ℕ := (pow2 L - 2) ^^^ ((pow2 L - 2) &&& allCover)

private lemma M_bit0 : M.testBit 0 = false := by
  have h : (pow2 L - 2).testBit 0 = false := rfl
  rw [M, Nat.testBit_xor, Nat.testBit_land, h]
  rfl

private lemma full_cover : ((M ||| allCover) &&& (pow2 L - 2)) = pow2 L - 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [M, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_land]
  cases (pow2 L - 2).testBit i <;> cases allCover.testBit i <;> rfl

private lemma hit (ps : List ℕ) (acc i : ℕ)
    (h : acc.testBit i = true ∨ ∃ p ∈ ps, (compMask p).testBit i = true) :
    (ps.foldl (fun a p => a ||| compMask p) acc).testBit i = true := by
  induction ps generalizing acc with
  | nil => simpa using h
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Nat.testBit_lor, Bool.or_eq_true]
    rcases h with ha | ⟨q, hq, hb⟩
    · exact Or.inl (Or.inl ha)
    rcases List.mem_cons.mp hq with rfl | hm
    · exact Or.inl (Or.inr hb)
    · exact Or.inr ⟨q,hm,hb⟩

private lemma testBit_foldl_lor (ps : List ℕ) (acc i : ℕ) :
    (ps.foldl (fun a p => a ||| compMask p) acc).testBit i = true →
      acc.testBit i = true ∨ ∃ p ∈ ps, (compMask p).testBit i = true := by
  induction ps generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    intro h
    rcases ih (acc ||| compMask p) h with h1 | ⟨q, hq, hb⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with ha | hp
      · exact Or.inl ha
      · exact Or.inr ⟨p, by simp, hp⟩
    · exact Or.inr ⟨q, by simp [hq], hb⟩

private lemma M_prime_iff {i : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    (2 * i + 1).Prime ↔ M.testBit i = true := by
  constructor
  · intro hp
    by_contra hM
    have hMf : M.testBit i = false := Bool.eq_false_iff.mpr hM
    have hmask : (pow2 L - 2).testBit i = true := by
      have heq : pow2 L - 2 = 2 * (2 ^ (L - 1) - 1) := by
        rw [pow2_eq (by simp [L])]
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have : L = (L - 1) + 1 := by simp [L]
          conv_lhs => rw [this, pow_succ']
        omega
      rw [heq]
      have : 2 * (2 ^ (L - 1) - 1) = 0 + 2 ^ 1 * (2 ^ (L - 1) - 1) := by ring
      rw [this, testBit_add_mul_two_pow 0 _ 1 i (by norm_num)]
      rw [if_neg (by omega), Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq]
      omega
    have hbit : ((M ||| allCover) &&& (pow2 L - 2)).testBit i = true := by
      rw [full_cover]; exact hmask
    rw [Nat.testBit_land, Nat.testBit_lor, hMf, Bool.false_or, Bool.and_eq_true] at hbit
    rcases testBit_foldl_lor oddPrimes 0 i hbit.1 with h0 | ⟨p, hpMem, hpb⟩
    · simp at h0
    · obtain ⟨hp3, hpB, hpOdd⟩ := oddPrimes_props p hpMem
      rw [testBit_compMask hp3 hpOdd hpB hiL] at hpb
      simp only [decide_eq_true_eq] at hpb
      rcases hp.eq_one_or_self_of_dvd p hpb.1 with h1 | hself <;> omega
  · intro hMt
    by_contra hnp
    have hge2 : 2 ≤ 2 * i + 1 := by omega
    set q := Nat.minFac (2 * i + 1)
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ 2 * i + 1 := Nat.minFac_dvd (2 * i + 1)
    have hqsq : q * q ≤ 2 * i + 1 := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      rwa [sq] at this
    have hqLt : q < 1325 := by
      simp only [L] at hiL
      nlinarith
    have hqNe2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqd
      omega
    have hqMem : q ∈ oddPrimes := by
      rcases oddPrimes_complete q hqLt hqp with h2 | hm
      · exact absurd h2 hqNe2
      · exact hm
    obtain ⟨hq3, hqB, hqOdd⟩ := oddPrimes_props q hqMem
    have hqLtN : q < 2 * i + 1 := by nlinarith [hqp.two_le]
    have hcb : (compMask q).testBit i = true := by
      rw [testBit_compMask hq3 hqOdd hqB hiL]
      exact decide_eq_true ⟨hqd, hqLtN⟩
    have blocked : allCover.testBit i = true :=
      hit oddPrimes 0 i (Or.inr ⟨q, hqMem, hcb⟩)
    rw [M, Nat.testBit_xor, Nat.testBit_land, blocked] at hMt
    cases h : (pow2 L - 2).testBit i <;> simp [h] at hMt

private def bitSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => bitSum x w + if x.testBit w then 1 else 0

private lemma bitSum_eq_of_lt {x K N : ℕ} (hK : K ≤ N) (hx : x < 2 ^ K) :
    bitSum x N = bitSum x K := by
  induction N with
  | zero =>
    have : K = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases h : K ≤ n
    · simp only [bitSum]
      have hbf : x.testBit n = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h))
      rw [hbf, if_neg (by decide), add_zero]
      exact ih h
    · have : K = n + 1 := by omega
      subst this; rfl

private lemma bitSum_and_mask (x K : ℕ) : ∀ m, m ≤ K → bitSum (x &&& (2 ^ K - 1)) m = bitSum x m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [bitSum]
    rw [bitSum_and_mask x K m (by omega)]
    rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
    simp [show m < K by omega]

private lemma count_prime_eq_bitSum (K : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    Nat.count Nat.Prime (2 * K + 1) = 1 + bitSum (M &&& (pow2 K - 1)) K := by
  rw [pow2_eq (by simp [L] at hKL; omega), bitSum_and_mask M K K le_rfl]
  induction K, hK using Nat.le_induction with
  | base =>
    have hc3 : Nat.count Nat.Prime 3 = 1 := by decide
    have h0 : M % 2 = 0 := by
      have := M_bit0
      simpa [Nat.testBit] using this
    simp [bitSum, hc3, h0]
  | succ k hk ih =>
    have hkL : k < L := by omega
    have hstep1 : Nat.count Nat.Prime (2 * (k + 1) + 1) =
        Nat.count Nat.Prime (2 * k + 1) +
          (if (2 * k + 1).Prime then 1 else 0) +
          (if (2 * k + 2).Prime then 1 else 0) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.count_succ, h2, Nat.count_succ, add_assoc]
    have heven : ¬ (2 * k + 2).Prime := by
      intro hp
      have h2 : 2 ∣ 2 * k + 2 := ⟨k + 1, by ring⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | hs <;> omega
    rw [hstep1, if_neg heven, add_zero, ih (by omega)]
    simp only [bitSum]
    have hiff := M_prime_iff hk hkL
    by_cases hbt : M.testBit k = true
    · rw [if_pos (hiff.mpr hbt), if_pos hbt]; omega
    · rw [if_neg (fun hp => hbt (hiff.mp hp)), if_neg hbt]; omega

private def lane (w x i : ℕ) : ℕ := (x >>> (i * w)) &&& (2 ^ w - 1)

private lemma lane_eq_mod (w x i : ℕ) : lane w x i = (x / 2 ^ (i * w)) % 2 ^ w := by
  simp [lane, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private def sumLanes (w x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumLanes w x m + lane w x m

private lemma sumLanes_one (x : ℕ) : ∀ m, sumLanes 1 x m = bitSum x m
  | 0 => rfl
  | m + 1 => by
    simp only [sumLanes, bitSum, sumLanes_one x m]
    congr 1
    simp [lane_eq_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases h : (x / 2 ^ m) % 2 = 1
    · simp [h]
    · have : (x / 2 ^ m) % 2 = 0 := by omega
      simp [this]

private lemma lane_add_of_lt {W : ℕ} :
    ∀ j a b, (∀ i, lane W a i + lane W b i < 2 ^ W) →
      lane W (a + b) j = lane W a j + lane W b j
  | 0, a, b, h => by
    have h0 := h 0
    simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | j + 1, a, b, h => by
    have h0 := h 0
    simp only [lane_eq_mod, zero_mul, pow_zero, Nat.div_one] at h0
    have hpos : 0 < 2 ^ W := by positivity
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      have ha : a = 2 ^ W * (a / 2 ^ W) + a % 2 ^ W := (Nat.div_add_mod a (2 ^ W)).symm
      have hb : b = 2 ^ W * (b / 2 ^ W) + b % 2 ^ W := (Nat.div_add_mod b (2 ^ W)).symm
      have hrew : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
        linarith
      rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
    have hshift (x i : ℕ) : lane W (x / 2 ^ W) i = lane W x (i + 1) := by
      simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [← hshift (a + b) j, hdiv,
      lane_add_of_lt j (a / 2 ^ W) (b / 2 ^ W) (fun i => by rw [hshift, hshift]; exact h (i + 1)),
      hshift, hshift]

private def swarMask (w m : ℕ) : ℕ := (pow2 w - 1) * geom (2 * w) m

private def swarStep (w m x : ℕ) : ℕ :=
  (x &&& swarMask w m) + ((x >>> w) &&& swarMask w m)

private lemma lane_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (x j : ℕ) :
    lane (2 * w) (x &&& swarMask w m) j = if j < m then lane w x (2 * j) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk2 : k < 2 * w
  · rw [decide_eq_true hk2, Bool.and_true]
    have hsm : swarMask w m = (2 ^ w - 1) * geomRec (2 * w) m := by
      unfold swarMask
      rw [pow2_eq (by omega), geom_eq_geomRec (by omega) hwB hmwB]
    rw [hsm, testBit_mul_geomRec hw m (j * (2 * w) + k)]
    have hmod : (j * (2 * w) + k) % (2 * w) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk2]
    have hlt_iff : j * (2 * w) + k < m * (2 * w) ↔ j < m := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    simp only [hmod, hlt_iff]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      have hidx : j * (2 * w) + k = 2 * j * w + k := by ring
      rw [hidx]
      by_cases hkw : k < w
      · simp [hkw, hjm]
      · simp [hkw, hjm]
    · simp [hjm]
  · rw [decide_eq_false hk2, Bool.and_false]
    split_ifs with hjm
    · simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      rw [decide_eq_false (by omega : ¬ k < w), Bool.and_false]
    · simp

private lemma lane_shift_and_swarMask {w m : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (x j : ℕ) :
    lane (2 * w) ((x >>> w) &&& swarMask w m) j = if j < m then lane w x (2 * j + 1) else 0 := by
  rw [lane_and_swarMask hw hwB hmwB (x >>> w) j]
  split_ifs with hjm
  · simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; ring
  · rfl

private lemma swarStep_lane {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j =
      if j < m then lane w x (2 * j) + lane w x (2 * j + 1) else 0 := by
  unfold swarStep
  have hbound : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hnc : ∀ i, lane (2 * w) (x &&& swarMask w m) i +
      lane (2 * w) ((x >>> w) &&& swarMask w m) i < 2 ^ (2 * w) := by
    intro i
    rw [lane_and_swarMask hw hwB hmwB x i, lane_shift_and_swarMask hw hwB hmwB x i]
    split_ifs
    · have h1 := hb (2 * i)
      have h2 := hb (2 * i + 1)
      omega
    · positivity
  rw [lane_add_of_lt j _ _ hnc, lane_and_swarMask hw hwB hmwB x j,
    lane_shift_and_swarMask hw hwB hmwB x j]
  split_ifs <;> rfl

private lemma swarStep_bound {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) (j : ℕ) :
    lane (2 * w) (swarStep w m x) j ≤ 2 * w := by
  rw [swarStep_lane hw hwB hmwB hb j]
  split_ifs
  · have := hb (2 * j); have := hb (2 * j + 1); omega
  · omega

private lemma swarStep_sumLanes {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) :
    ∀ k, k ≤ m → sumLanes (2 * w) (swarStep w m x) k = sumLanes w x (2 * k)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumLanes, swarStep_sumLanes hw hwB hmwB hb k (by omega)]
    rw [swarStep_lane hw hwB hmwB hb k, if_pos (by omega)]
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k, sumLanes, sumLanes, add_assoc]

private lemma swarStep_lt {w m x : ℕ} (hw : 0 < w) (hwB : 2 * w < 1048576)
    (hmwB : m * (2 * w) < 1048576) (hb : ∀ i, lane w x i ≤ w) :
    swarStep w m x < 2 ^ (m * (2 * w)) := by
  have hz : swarStep w m x / 2 ^ (m * (2 * w)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    set t := m * (2 * w) + k
    have ht : m * (2 * w) ≤ t := Nat.le_add_right _ _
    have hq : m ≤ t / (2 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr ht
    set j := t / (2 * w)
    set r := t % (2 * w)
    have htr : t = j * (2 * w) + r := by
      have := Nat.div_add_mod t (2 * w)
      rw [mul_comm] at this
      exact this.symm
    have hrlt : r < 2 * w := Nat.mod_lt _ (by omega)
    have hlj : lane (2 * w) (swarStep w m x) j = 0 := by
      rw [swarStep_lane hw hwB hmwB hb j, if_neg (by omega)]
    have hbit : (lane (2 * w) (swarStep w m x) j).testBit r = false := by
      rw [hlj]; simp
    simp only [lane, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hrlt, Bool.and_true] at hbit
    rwa [htr]
  rcases Nat.div_eq_zero_iff.mp hz with h0 | hlt
  · exfalso; exact (Nat.two_pow_pos _).ne' h0
  · exact hlt

private lemma sumLanes_shift (W x : ℕ) : ∀ m, sumLanes W x (m + 1) = lane W x 0 + sumLanes W (x / 2 ^ W) m
  | 0 => by simp [sumLanes]
  | m + 1 => by
    rw [sumLanes, sumLanes_shift W x m, sumLanes]
    have hshift : lane W (x / 2 ^ W) m = lane W x (m + 1) := by
      simp only [lane_eq_mod, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshift, add_assoc]

private lemma sumLanes_mod {W : ℕ} (hW : 2 ≤ W) :
    ∀ m x, x < 2 ^ (m * W) → sumLanes W x m % (2 ^ W - 1) = x % (2 ^ W - 1)
  | 0, x, hx => by
    simp at hx; subst hx; simp [sumLanes]
  | m + 1, x, hx => by
    rw [sumLanes_shift]
    have hdiv_lt : x / 2 ^ W < 2 ^ (m * W) := by
      rw [add_mul, one_mul, pow_add] at hx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ih := sumLanes_mod hW m (x / 2 ^ W) hdiv_lt
    have hpow_ge : 4 ≤ 2 ^ W := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    have h1lt : 1 < 2 ^ W - 1 := by omega
    have hpow_mod : 2 ^ W % (2 ^ W - 1) = 1 := by
      have hsub : 2 ^ W = 1 + (2 ^ W - 1) := by omega
      conv_lhs => arg 1; rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have hl0 : lane W x 0 = x % 2 ^ W := by
      simp [lane_eq_mod]
    rw [hl0]
    have hx_split : x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
    calc (x % 2 ^ W + sumLanes W (x / 2 ^ W) m) % (2 ^ W - 1)
        = (x % 2 ^ W % (2 ^ W - 1) + sumLanes W (x / 2 ^ W) m % (2 ^ W - 1)) % (2 ^ W - 1) := Nat.add_mod _ _ _
      _ = (x % 2 ^ W % (2 ^ W - 1) + x / 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [ih]
      _ = (x / 2 ^ W % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by rw [add_comm]
      _ = ((2 ^ W % (2 ^ W - 1) * (x / 2 ^ W % (2 ^ W - 1))) % (2 ^ W - 1) +
            x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by
          rw [hpow_mod, one_mul, Nat.mod_mod]
      _ = ((2 ^ W * (x / 2 ^ W)) % (2 ^ W - 1) + x % 2 ^ W % (2 ^ W - 1)) % (2 ^ W - 1) := by
          rw [← Nat.mul_mod]
      _ = (2 ^ W * (x / 2 ^ W) + x % 2 ^ W) % (2 ^ W - 1) := (Nat.add_mod _ _ _).symm
      _ = x % (2 ^ W - 1) := by rw [← hx_split]

private lemma sumLanes_le {W x : ℕ} (hb : ∀ i, lane W x i ≤ W) : ∀ m, sumLanes W x m ≤ m * W
  | 0 => by simp [sumLanes]
  | m + 1 => by
    simp only [sumLanes]
    have h1 := sumLanes_le hb m
    have h2 := hb m
    rw [add_mul, one_mul]; omega

private def swarPop (x : ℕ) : ℕ :=
  let x1 := swarStep 1 438656 x
  let x2 := swarStep 2 219328 x1
  let x3 := swarStep 4 109664 x2
  let x4 := swarStep 8 54832 x3
  let x5 := swarStep 16 27416 x4
  x5 % (pow2 32 - 1)

private lemma swarPop_eq_bitSum {x : ℕ} (_hx : x < 2 ^ 877312) : swarPop x = bitSum x 877312 := by
  have b0 : ∀ i, lane 1 x i ≤ 1 := by
    intro i; rw [lane_eq_mod]; norm_num; omega
  have b1 : ∀ i, lane 2 (swarStep 1 438656 x) i ≤ 2 :=
    swarStep_bound (by norm_num) (by norm_num) (by norm_num) b0
  have b2 : ∀ i, lane 4 (swarStep 2 219328 (swarStep 1 438656 x)) i ≤ 4 :=
    swarStep_bound (by norm_num) (by norm_num) (by norm_num) b1
  have b3 : ∀ i, lane 8 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x))) i ≤ 8 :=
    swarStep_bound (by norm_num) (by norm_num) (by norm_num) b2
  have b4 : ∀ i, lane 16 (swarStep 8 54832 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x)))) i ≤ 16 :=
    swarStep_bound (by norm_num) (by norm_num) (by norm_num) b3
  have b5 : ∀ i, lane 32 (swarStep 16 27416 (swarStep 8 54832 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x))))) i ≤ 32 :=
    swarStep_bound (by norm_num) (by norm_num) (by norm_num) b4
  have hlt5 : swarStep 16 27416 (swarStep 8 54832 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x)))) < 2 ^ (27416 * 32) :=
    swarStep_lt (by norm_num) (by norm_num) (by norm_num) b4
  have hsum : sumLanes 32 (swarStep 16 27416 (swarStep 8 54832 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x))))) 27416 = bitSum x 877312 := by
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b4 27416 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b3 54832 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b2 109664 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b1 219328 le_rfl]
    rw [swarStep_sumLanes (by norm_num) (by norm_num) (by norm_num) b0 438656 le_rfl]
    exact sumLanes_one x 877312
  have hle5 : sumLanes 32 (swarStep 16 27416 (swarStep 8 54832 (swarStep 4 109664 (swarStep 2 219328 (swarStep 1 438656 x))))) 27416 < 2 ^ 32 - 1 := by
    have := sumLanes_le b5 27416
    norm_num at this ⊢
    omega
  unfold swarPop
  rw [pow2_eq (by norm_num), ← sumLanes_mod (by norm_num) 27416 _ hlt5, Nat.mod_eq_of_lt hle5, hsum]

private lemma count_prime_eq_swar (K : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    Nat.count Nat.Prime (2 * K + 1) = 1 + swarPop (M &&& (pow2 K - 1)) := by
  rw [count_prime_eq_bitSum K hK hKL]
  congr 1
  have hlt : M &&& (pow2 K - 1) < 2 ^ K := by
    rw [pow2_eq (by simp [L] at hKL; omega), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  have hlt877312 : M &&& (pow2 K - 1) < 2 ^ 877312 :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by simp [L] at hKL; omega))
  rw [swarPop_eq_bitSum hlt877312]
  exact (bitSum_eq_of_lt (by simp [L] at hKL; omega) hlt).symm

private lemma prime_of_no_dvd {n B fuel : ℕ} (hn : 2 ≤ n) (hB : n < (B + 1) * (B + 1))
    (hf : B - 1 ≤ 2 ^ fuel)
    (h : allRange (fun d => n % d != 0) fuel 2 (B - 1) = true) : n.Prime := by
  by_contra hnp
  set q := Nat.minFac n
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ n := Nat.minFac_dvd n
  have hqsq : q * q ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have hq2 : 2 ≤ q := hqp.two_le
  have hqB : q ≤ B := by nlinarith
  have hnd := allRange_spec (fun d => n % d != 0) fuel 2 (B - 1) hf h q hq2 (by omega)
  rw [bne_iff_ne] at hnd
  exact hnd (Nat.mod_eq_zero_of_dvd hqd)

/-- Count and certify a selected prime using the resulting odd-prime sieve. -/
private lemma ranked_prime (p n : ℕ) (hp : p.Prime) (hpo : p % 2 = 1)
    (hL : p / 2 ≤ L) (hn : 2 ≤ n)
    (count : swarPop (M &&& (pow2 (p / 2) - 1)) = n - 2) :
    prime n = p := by
  have hc : Nat.count Nat.Prime p = n - 1 := by
    have := count_prime_eq_swar (p / 2) (by have := hp.two_le; omega) hL
    rw [count, show 2*(p/2)+1=p by omega] at this
    omega
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

private lemma test_prime (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 1754609)
    (check : allRange (fun d => n % d != 0) 11 2 1323 = true) : n.Prime :=
  prime_of_no_dvd (B := 1324) (fuel := 11) hl (by omega) (by norm_num) check

private lemma rank_1777 : prime 1777 = 15227 :=
  ranked_prime 15227 1777 (test_prime _ (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private lemma image_1777 : f 1777 = 13451 := by
  rw [f, rank_1777]

private lemma rank_13451 : prime 13451 = 145391 :=
  ranked_prime 145391 13451 (test_prime _ (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private lemma image_13451 : f 13451 = 131941 := by
  rw [f, rank_13451]

private lemma rank_131941 : prime 131941 = 1754609 :=
  ranked_prime 1754609 131941 (test_prime _ (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)

private lemma image_131941 : f 131941 = 1622669 := by
  rw [f, rank_131941]

/-- The same witness works on the larger range 1 through 1777. -/
theorem uniform_witness : ∀ n : ℕ, n ≤ 1777 → ∃ p : ℕ, n ≤ p ∧ p ∈ S := by
  intro n hn
  refine ⟨1777, hn, ?_, ?_, ?_, ?_⟩
  · exact test_prime _ (by decide) (by decide) (by decide +kernel)
  · rw [image_1777]
    exact test_prime _ (by decide) (by decide) (by decide +kernel)
  · rw [image_1777,image_13451]
    exact test_prime _ (by decide) (by decide) (by decide +kernel)
  · rw [image_1777,image_13451,image_131941]
    exact test_prime _ (by decide) (by decide) (by decide +kernel)

end OMA.S_oeis_a235934_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a235934_R1_H2_R1_H2_R1.H1 := by
  intro N _ hN
  exact OMA.S_oeis_a235934_R1_H2_R1_H2_R1_H1.uniform_witness N (by omega)
