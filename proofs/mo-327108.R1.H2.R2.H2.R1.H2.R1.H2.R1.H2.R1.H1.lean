import OMAReductions.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-327108.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Base-2^410 pentagonal lifting to index 12707 with O(1) bitmask lane-bound check.

namespace PartitionGCD3272

open Finset

private def lane (b n x : ℕ) : ℕ := x / b ^ n % b

private lemma splitSum (b : ℕ) (s : Finset ℕ) (u : ℕ → ℕ) :
    (∑ k ∈ s, u k) = (∑ k ∈ s, u k % b) + b * ∑ k ∈ s, u k / b := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl (fun k _ => (Nat.mod_add_div (u k) b).symm)

private lemma lane_succ (b n x : ℕ) : lane b (n + 1) x = lane b n (x / b) := by
  rw [lane, lane, Nat.div_div_eq_div_mul, pow_succ']

private lemma columns {b : ℕ} (hb : 1 < b) (s : Finset ℕ) (N a : ℕ) (u v : ℕ → ℕ)
    (h : (∑ k ∈ s, u k) ≡ a + ∑ k ∈ s, v k [MOD b ^ N])
    (hu : ∀ n < N, (∑ k ∈ s, lane b n (u k)) < b)
    (hv : ∀ n < N, lane b n a + (∑ k ∈ s, lane b n (v k)) < b) :
    ∀ n < N, (∑ k ∈ s, lane b n (u k)) = lane b n a + ∑ k ∈ s, lane b n (v k) := by
  induction N generalizing a u v with
  | zero => intro n hn; omega
  | succ N ih =>
    have h0 := hu 0 (by omega)
    have h1 := hv 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at h0 h1
    have ha : a + ∑ k ∈ s, v k =
        (a % b + ∑ k ∈ s, v k % b) + b * (a / b + ∑ k ∈ s, v k / b) := by
      calc
        _ = a % b + b * (a / b) + ((∑ k ∈ s, v k % b) + b * ∑ k ∈ s, v k / b) :=
          congrArg₂ (· + ·) (Nat.mod_add_div a b).symm (splitSum b s v)
        _ = _ := by ring
    rw [pow_succ', splitSum b s u, ha] at h
    have e := h.of_dvd (dvd_mul_right b (b ^ N))
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1] at e
    intro n hn
    cases n with
    | zero => simpa only [lane, pow_zero, Nat.div_one] using e
    | succ n =>
      rw [e] at h
      have hh := Nat.ModEq.mul_left_cancel' (by omega : b ≠ 0)
        (Nat.ModEq.add_left_cancel' _ h)
      simp only [lane_succ]
      apply ih (a / b) (fun k => u k / b) (fun k => v k / b) hh _ _ n (by omega)
      · intro i hi
        simpa only [lane_succ] using hu (i + 1) (by omega)
      · intro i hi
        simpa only [lane_succ] using hv (i + 1) (by omega)

private lemma lane_shift {b : ℕ} (hb : 1 < b) (n j t : ℕ) :
    lane b n (b ^ j * t) = if j ≤ n then lane b (n - j) t else 0 := by
  unfold lane
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_div_mul_left _ _ (pow_pos (by omega : 0 < b) j)]
  · have hj : n + 1 ≤ j := by omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj
    rw [hi, pow_add, pow_succ, mul_assoc, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < b) n)]
    simp

private lemma lane_one {b : ℕ} (hb : 1 < b) (n : ℕ) :
    lane b n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [lane, Nat.mod_eq_of_lt hb]
  | succ n =>
    have h : 1 < b ^ (n + 1) := one_lt_pow₀ hb (by omega)
    simp [lane, Nat.div_eq_of_lt h]

private def plusOff (k : ℕ) := if k % 2 = 0 then k * (3 * k + 1) / 2 else (k + 1) * (3 * k + 2) / 2
private def minusOff (k : ℕ) := if k % 2 = 0 then (k + 1) * (3 * k + 2) / 2 else k * (3 * k + 1) / 2

private def evalMask (w K : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range K).map (fun k => (1 : ℕ) <<< (w * f k))).sum

private def width : ℕ := 410
private def count : ℕ := 12708
private def terms : ℕ := 94
private def plus : ℕ := evalMask width terms plusOff
private def minus : ℕ := evalMask width terms minusOff
private def radix : ℕ := 2 ^ width

private def refineTable (depth : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i x =>
    let m := radix ^ min count (2 ^ (i + 1))
    let a := (m + (minus % m) - (plus % m)) % m
    (x * ((2 + a * x) % m)) % m) depth

private def full : ℕ := refineTable 14

private def cell (x n : ℕ) : ℕ :=
  (x >>> (width * n)) % radix

private def entry (i : ℕ) := cell full i

private def repMask : ℕ → ℕ
  | 0 => (2 ^ 8 - 1) <<< 402
  | k + 1 => let h := repMask k; h ||| (h <<< (width * 2 ^ k))

private lemma repMask_testBit (d : ℕ) :
    ∀ i < 2 ^ d, ∀ b, 402 ≤ b → b < width → (repMask d).testBit (width * i + b) = true := by
  induction d with
  | zero =>
    intro i hi b hb1 hb2
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [repMask, mul_zero, zero_add, Nat.testBit_shiftLeft, ge_iff_le, hb1, decide_true]
    have h8 : b - 402 < 8 := by unfold width at hb2; omega
    generalize b - 402 = k at h8 ⊢
    interval_cases k <;> rfl
  | succ d ih =>
    intro i hi b hb1 hb2
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases h : i < 2 ^ d
    · rw [ih i h b hb1 hb2, Bool.true_or]
    · have hle : width * 2 ^ d ≤ width * i + b := by
        have : 2 ^ d ≤ i := by omega
        have := Nat.mul_le_mul_left width this
        omega
      have hsub : width * i + b - width * 2 ^ d = width * (i - 2 ^ d) + b := by
        have : 2 ^ d ≤ i := by omega
        have := Nat.mul_le_mul_left width this
        rw [Nat.mul_sub_left_distrib]
        omega
      have hlt : i - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
      rw [decide_eq_true hle, Bool.true_and, hsub, ih (i - 2 ^ d) hlt b hb1 hb2, Bool.or_true]

set_option maxHeartbeats 8000000 in
private theorem packed : evalMask width terms plusOff * full ≡
    1 + evalMask width terms minusOff * full [MOD (2 ^ width) ^ count] := by
  rw [Nat.ModEq]
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem mask_zero : full &&& repMask 14 = 0 := by
  decide +kernel

private theorem checks : ∀ i < count, entry i < 2 ^ 402 := by
  intro i hi
  have hlt_pow : i < 2 ^ 14 := by unfold count at hi; omega
  have hbit : ∀ b, 402 ≤ b → (entry i).testBit b = false := by
    intro b hb
    unfold entry cell radix
    rw [Nat.testBit_mod_two_pow]
    by_cases hbw : b < width
    · rw [decide_eq_true hbw, Bool.true_and, Nat.testBit_shiftRight]
      have hm := repMask_testBit 14 i hlt_pow b hb hbw
      have hz := congrArg (fun z => Nat.testBit z (width * i + b)) mask_zero
      rw [Nat.testBit_and, Nat.zero_testBit, hm, Bool.and_true] at hz
      exact hz
    · rw [decide_eq_false hbw, Bool.false_and]
  have hmod : entry i % 2 ^ 402 = entry i := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases h : b < 402
    · simp [h]
    · simp [h, hbit b (by omega)]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

private lemma mask_eval (w K : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    evalMask w K f * t = ∑ k ∈ range K, (2 ^ w) ^ f k * t := by
  unfold evalMask
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_mul]
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]

private lemma bound_sum {K b n x U : ℕ}
    (hb : 1 < b) (f : ℕ → ℕ) (h : ∀ i ≤ n, lane b i x < U) :
    (∑ k ∈ range K, lane b n (b ^ (f k) * x)) ≤ K * U := by
  calc
    _ ≤ ∑ _k ∈ range K, U := by
      refine sum_le_sum ?_
      intro k _
      rw [lane_shift hb]
      split
      · exact (h _ (Nat.sub_le _ _)).le
      · exact Nat.zero_le _
    _ = _ := by simp

private lemma residue_rows {K N b U x : ℕ} (hb : 1 < b) (hlim : 1 + K * U < b)
    (hu : ∀ i < N, lane b i x < U)
    (hh : (∑ k ∈ range K, b ^ (plusOff k) * x) ≡
      1 + (∑ k ∈ range K, b ^ (minusOff k) * x) [MOD b ^ N]) :
    ∀ i < N, (∑ k ∈ range K, (-1 : ℤ) ^ k *
      ((if k * (3 * k + 1) / 2 ≤ i then
        (lane b (i - k * (3 * k + 1) / 2) x : ℤ) else 0) -
       (if (k + 1) * (3 * k + 2) / 2 ≤ i then
        (lane b (i - (k + 1) * (3 * k + 2) / 2) x : ℤ) else 0))) =
      if i = 0 then 1 else 0 := by
  have hc := columns hb (range K) N 1 (fun k => b ^ plusOff k * x)
    (fun k => b ^ minusOff k * x) hh
  have hmax (f : ℕ → ℕ) (n : ℕ) (hn : n < N) :=
    bound_sum (K := K) (n := n) hb f (fun i hi => hu i (lt_of_le_of_lt hi hn))
  specialize hc (fun n hn => (hmax plusOff n hn).trans_lt (by omega))
    (fun n hn => by
      have := hmax minusOff n hn
      rw [lane_one hb]
      split <;> omega)
  intro i hi
  have h := congrArg (fun z : ℕ => (z : ℤ)) (hc i hi)
  simp only [lane_one hb, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [← sub_eq_iff_eq_add.mpr h, ← Finset.sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k _
  rw [lane_shift hb, lane_shift hb]
  by_cases hpar : k % 2 = 0
  · have hsgn := (Nat.even_iff.mpr hpar).neg_one_pow (α := ℤ)
    simp only [plusOff, minusOff, hpar, if_true, hsgn, one_mul, Nat.cast_ite, Nat.cast_zero]
  · have ho : Odd k := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp hpar)
    rw [ho.neg_one_pow]
    simp only [plusOff, minusOff, if_neg hpar, neg_one_mul, neg_sub, Nat.cast_ite, Nat.cast_zero]

private lemma entry_eq (n : ℕ) : entry n = lane radix n full := by
  rw [entry, cell, Nat.shiftRight_eq_div_pow, pow_mul, lane]
  rfl

private theorem counts : ∀ i ≤ 12707, Fintype.card (Nat.Partition i) = entry i := by
  have h : (∑ k ∈ range terms, radix ^ (plusOff k) * full) ≡
      1 + ∑ k ∈ range terms, radix ^ (minusOff k) * full [MOD radix ^ count] := by
    rw [radix, ← mask_eval, ← mask_eval]
    exact packed
  have hc : ∀ i < count, lane radix i full < 2 ^ 402 := by
    intro i hi
    rw [← entry_eq]
    exact checks i hi
  have hr := residue_rows (by decide +kernel : 1 < radix)
    (by decide +kernel : 1 + terms * 2 ^ 402 < radix) hc h
  refine OMA.R_mo_327108_R1_H2_R2.check_table (K := 93) (by decide) ?_
  intro i
  dsimp only
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [entry_eq]
  exact hr i.val i.isLt

private def first (q : ℕ) : ℕ :=
  (0x20ec000000000000000004924000c68c00000000000000000350000000000008680000291c000000000000000001aac0000000000c168000000000000000000000000000000000000000000000024400000000000b140000000000000000000000002528000000000065d000000000000000000000000021fc000000000000000003064000000000014dc000000000000000000294000000000000000000000000000000000000000e040000000000000000000000002e30000000000000000000000000000000000000000e78000000000000000000000000000000000000006c280000000000000000027b800000000001e1400096d8000000000020a000048040000000000000000000000000000000a4b4000000000000000000000000000000000000001114000000000000000001ca00001c3c0000000000751800000000000000000000000016380000000000000000032fc00000000000dd0000160800000000002450000000000000000000000000000000000000000000000b6e8000000000000000000000000000000034d00000000000000000000000000000000000000000000000000000000000029800000000000000000000000001be8000000000000000001f28000000000000000002efc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087c0000000000000000027f000049ec000000000000000000000000000000000000005c8c000000000025c00007c1800000000003c98000000000000000004b4c0000d50000000000000000002b78000000000032240000298000000000000000000000000000000000000000000000000000000000000378000000000000000000000000000000004c00000000000000000000000000000000000000005bc000000000000000001f600004a8800000000000000000586c000000000000000001034000000000055480000000000000000000000000000000000000032680000000000000000000000001ddc00000000000000000049800000000000000000010c000000000000000000000000000000026100000000000000000000000000738000000000000000000000000000000016640000878000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000006c1c0000000000000000015e4000000000000000000000000011400000000000000000260c000000000000000000a3c000000000013a000003480000000000014800000000000000000000000000000000000000000000000000000000000052c0000000000000000054b800023340000000000000000000000000000000390800029d800000000000000000000000000000003c4800000000000000000052c000376c00000000000000000000000000000001adc00000e00000000000000000005140000000000531c00000000000000000000000000000000000000136c0000000000000000012e000000000000000000000000008dc000000000000000003ab8000000000000000001a000000000000133400000000000000000000000000000000000000000000020e00000000000000000008f8000000000000000001470000000000042fc0000000000000000000000000d58000000000000000000000000000000065000000000000000000000000001310000000000020d000000000000000000000000000000000000000000000000000000000000000000003ec00000000004dc4000217000000000002928000000000000000000000000000000000000000000000736800000000000b28000074c00000000000e500000000000000000000000000000000000000000000000d38000000000000000000000000000000053b400001d800000000003c700002a8c0000000000000000000000000000000729c00053fc000000000000000000000000000000000000000284000000000000000000000000000000025c40000000000000000000000000000000000000000000005ca4000000000021a8000000000000000000000000091800000000002eec00000000000000000026000000000000000000000000014e800000000004754000000000000000004ba80000000000000000077d8000000000000000000000000719800000000000000000000000000000000a40000000000000000000000000051800000000000000000000000000000000bec0000000000000000000000000bec0000000000000000003b4000000000041e80000000000000000000000000000000000000010140001ab000000000000000000192c00000000000000000101c000000000098c40001c7800000000000000000000000000000007c88000000000000000000000000000000000000003d200001ea000000000004b40000000000000000001d1c0000000000000000022e000005bc0000000000000000019080000000000000000032940000000000000000000000000000000420400000000000000000065c00068880000000000000000047380000000000000000014e40000000000000000000000000000000128c000000000000000000a840000000000000000000000000000000000000000000000000000000000018dc0001b940000000000000000000000000000000000000014cc0000000000000000003000000000000374400000000000000000000000079d4000000000011140000000000000000000000000e4400000000000000000000000000000000000000280c0000000000027000001e40000000000190c00000000000000000000000044f4000000000000000005370000000000023f800000000000000000596c0002fd40000000000000000000000000000000084000020a8000000000000000000000000000000000f0000000000000000000000000191c000000000052e4000000000000000000000000192c000000000000000000fa000000000000dd800000000000000000016c000000000000000004e8c00000000000000000000000009b00000000000000000058400000000000041400003a40000000000000000000000000000000151000000000000000000104800000000000000000000000000000000000000000000002f800000000006f940000d70000000000003a400000000000000000000000000000000000000000000002dc0000000000000000000000000000000017c0007470000000000013a0000000000000000001f800001128000000000000000004308000000000000000000b680000000000000000014e00000000000000000000000000000000101c0000dc8000000000000000000dc800000000001d880002f9c0000000000091c000000000000000000000000000000000000000a00000000000000000000000000000000000000003000000269c00000000004bf4000303c000000000000000000000000000000010cc00005c00000000000000000026fc00000000000000000045000000000001270000000000000000004ef400000000000000000032c00005340000000000000000000000000000000303c000286800000000000000000419000000000000b68000000000000000000000000000000000000000000000056400000000002a980000b94000000000002b000000340000000000237800000000000000000000000009b0000000000000000000fa8000000000001ec00000000000000000047c00006440000000000141c0000000000000000002dc0000174000000000000000000368000000000000000001964000000000006040000bec000000000007b4000000000000000000d0c000016c0000000000000000003000000000000026c0000adc00000000000518000000000000000000000000000000000000000000000 >>> (14 * q)) % (2 ^ 14)

private def fact (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) n

private lemma fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * fact n = (n + 1) * n.factorial
    rw [ih]

private def isSmallPrime (q : ℕ) : Bool :=
  11 < q &&
  (q % 2 != 0) && (q % 3 != 0) && (q % 5 != 0) && (q % 7 != 0) && (q % 11 != 0) &&
  (q == 13 || q % 13 != 0) && (q == 17 || q % 17 != 0) && (q == 19 || q % 19 != 0) &&
  (q == 23 || q % 23 != 0) && (q == 29 || q % 29 != 0) && (q == 31 || q % 31 != 0) &&
  (q == 37 || q % 37 != 0)

private lemma isSmallPrime_of_prime {q : ℕ} (hq : q.Prime) (hl : 11 < q) :
    isSmallPrime q = true := by
  have hnd : ∀ p : ℕ, p.Prime → q ≠ p → q % p ≠ 0 := by
    intro p hp hne hmod
    have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hne h2.symm
  have hor : ∀ p : ℕ, p.Prime → q = p ∨ q % p ≠ 0 := fun p hp =>
    if h : q = p then Or.inl h else Or.inr (hnd p hp h)
  unfold isSmallPrime
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,
    hnd 2 (by decide) (by omega)⟩,
    hnd 3 (by decide) (by omega)⟩,
    hnd 5 (by decide) (by omega)⟩,
    hnd 7 (by decide) (by omega)⟩,
    hnd 11 (by decide) (by omega)⟩,
    hor 13 (by decide)⟩,
    hor 17 (by decide)⟩,
    hor 19 (by decide)⟩,
    hor 23 (by decide)⟩,
    hor 29 (by decide)⟩,
    hor 31 (by decide)⟩,
    hor 37 (by decide)⟩

private def checkOne (tbl q : ℕ) : Bool :=
  let f0 := first q
  let v0 := cell tbl f0
  if q == 809 then
    let v1 := cell tbl 2887
    decide (f0 ≤ 12707) && (v0 % 809 == 0) && ((v0 / 809) % 2 != 0) &&
    (v1 % 809 == 0) && ((v1 / 809) % 3 != 0)
  else
    decide (f0 ≤ 12707) && (v0 % q == 0) && ((v0 / q).gcd (fact (3272 / q)) == 1)

private def checkAll (tbl : ℕ) : Bool :=
  (List.range 1637).all fun q =>
    if isSmallPrime q then checkOne tbl q else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem checkAll_ok : checkAll full = true := by
  decide +kernel

private lemma coprime_of_mod_ne_zero {v p : ℕ} (hp : p.Prime) (h : v % p ≠ 0) :
    Nat.Coprime v p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => h (Nat.mod_eq_zero_of_dvd hd)).symm

private lemma gcd_mul_eq_of_dvd_coprime {v q d : ℕ}
    (hq : v % q = 0) (hc : Nat.Coprime (v / q) d) : v.gcd (q * d) = q := by
  have hdiv : q * (v / q) = v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hq)
  rw [← hdiv, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem through3272 {q M : ℕ} (hq : q.Prime) (hl : 11 < q) (hd : q ∣ M)
    (hlt : q < M) (hu : M ≤ 3272) :
    ∃ i ≤ 12707, (Fintype.card (Nat.Partition i)).gcd M = q := by
  obtain ⟨d, rfl⟩ := hd
  have hd2 : 2 ≤ d := by
    by_contra! h
    have : q * d ≤ q * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq2 : q * 2 ≤ q * d := Nat.mul_le_mul_left _ hd2
  have hq_lt : q < 1637 := by omega
  have hd' : d ≤ 3272 / q := (Nat.le_div_iff_mul_le hq.pos).mpr (Nat.mul_comm q d ▸ hu)
  have hsp : isSmallPrime q = true := isSmallPrime_of_prime hq hl
  have h1 := List.all_eq_true.mp checkAll_ok q (List.mem_range.mpr hq_lt)
  simp only [hsp, ↓reduceIte, checkOne] at h1
  by_cases hq809 : q = 809
  · subst hq809
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, ne_eq] at h1
    rcases h1 with ⟨⟨⟨⟨hf0, hv0m⟩, hv02⟩, hv1m⟩, hv13⟩
    have hd4 : d ≤ 4 := by omega
    have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine ⟨first 809, hf0, ?_⟩
      rw [counts _ hf0]
      dsimp only [entry]
      exact gcd_mul_eq_of_dvd_coprime hv0m (coprime_of_mod_ne_zero Nat.prime_two hv02)
    · refine ⟨2887, by omega, ?_⟩
      rw [counts _ (by omega)]
      dsimp only [entry]
      exact gcd_mul_eq_of_dvd_coprime hv1m (coprime_of_mod_ne_zero Nat.prime_three hv13)
    · refine ⟨first 809, hf0, ?_⟩
      rw [counts _ hf0]
      dsimp only [entry]
      exact gcd_mul_eq_of_dvd_coprime hv0m
        ((coprime_of_mod_ne_zero Nat.prime_two hv02).pow_right 2)
  · have hqne : (q == 809) = false := beq_false_of_ne hq809
    simp only [hqne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h1
    rcases h1 with ⟨⟨hf0, hvm⟩, hgcd⟩
    refine ⟨first q, hf0, ?_⟩
    rw [counts _ hf0]
    have hcop_fact : Nat.Coprime (entry (first q) / q) (3272 / q).factorial := by
      rw [Nat.Coprime, ← fact_eq_factorial]
      exact hgcd
    have hdvd_fact : d ∣ (3272 / q).factorial := Nat.dvd_factorial (by omega) hd'
    exact gcd_mul_eq_of_dvd_coprime hvm (hcop_fact.coprime_dvd_right hdvd_fact)

end PartitionGCD3272

theorem OMA.solution : OMA.R_mo_327108_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M hm hu hpow _ _ q hq hd hl
  have hlt : q < M := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ?_
    rintro rfl
    exact hpow hq.isPrimePow
  obtain ⟨i, _, hi⟩ := PartitionGCD3272.through3272 hq hl hd hlt hu
  exact ⟨i, hi⟩
