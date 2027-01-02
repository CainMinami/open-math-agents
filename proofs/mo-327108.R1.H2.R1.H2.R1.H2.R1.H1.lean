import OMAReductions.R_mo_327108_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-327108.R1.H2.R1.H2.R1.H2.R1.H1
-- Base-2^298 pentagonal Newton lifting to index 6811 with O(1) bitmask lane-bound check
-- and 8-way unrolled binary-split residue coverage masks for all 99 odd non-prime-power M in (301, 602].

namespace PartitionCover602

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private theorem pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    rw [mul_comm]
    set d := i + 1
    have hd : 0 < d := Nat.succ_pos i
    let f1 : ℕ → ℕ → ℤ := fun _ _ => 1
    set S : ℤ⟦X⟧ := 1 + ∑' j : ℕ, f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
    have hS_coeff : ∀ m : ℕ, S.coeff m = if d ∣ m then 1 else 0 := by
      intro m
      have hsum := (Nat.Partition.summable_genFun_term f1 i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff ℤ m)
      have hadd : S.coeff m = (1 : ℤ⟦X⟧).coeff m +
          ∑' j : ℕ, (coeff m) (f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) :=
        (map_add (coeff m) 1 _).trans (congrArg ((coeff m 1) + ·) hsum)
      rw [hadd, coeff_one]
      simp only [f1, one_smul, coeff_X_pow]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, dvd_zero]
        have : ∀ x : ℕ, 0 ≠ (i + 1) * (x + 1) := fun x => (Nat.mul_pos hd (Nat.succ_pos x)).ne
        simp [this]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hdm : d ∣ m
        · obtain ⟨q, rfl⟩ := hdm
          have hq : 0 < q := by
            rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
            · simp at hm0
            · exact hq
          rw [if_pos ⟨q, rfl⟩, tsum_eq_single (q - 1)]
          · simp [d, Nat.sub_add_cancel hq]
          · intro b hb
            have : (i + 1) * q ≠ (i + 1) * (b + 1) := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd heq
              omega
            simp [d, this]
        · rw [if_neg hdm]
          convert tsum_zero with b
          have : m ≠ (i + 1) * (b + 1) := fun h => hdm ⟨b + 1, h⟩
          simp [this]
    ext m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hS_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · have : ¬ d ≤ 0 := by omega
      simp [this]
    · simp only [coeff_one, hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, hS_coeff]
        by_cases h : d ∣ m
        · obtain ⟨q, rfl⟩ := h
          have hsub_dvd : d ∣ d * q - d := ⟨q - 1, (Nat.mul_sub_one d q).symm⟩
          rw [if_pos ⟨q, rfl⟩, if_pos hsub_dvd, sub_self]
        · have hsub_ndvd : ¬ d ∣ m - d := by
            rintro ⟨q, hq⟩
            exact h ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          rw [if_neg h, if_neg hsub_ndvd, sub_self]
      · have hndvd : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hdm, hndvd]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one

private lemma pentagonal_bounds (k : ℕ) :
    pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 ∧
    pentagonal ((k : ℤ) + 1) = (k + 1) * (3 * k + 2) / 2 := by
  constructor <;> grind [pentagonal_def]

private lemma euler_row (n K : ℕ) (hK : n < K * (3 * K + 1) / 2) :
    (∑ k ∈ Finset.range K, (-1 : ℤ)^k *
      ((if k * (3 * k + 1) / 2 ≤ n then
          (Fintype.card (Nat.Partition (n - k * (3 * k + 1) / 2)) : ℤ) else 0) -
       (if (k+1) * (3 * k + 2) / 2 ≤ n then
          (Fintype.card (Nat.Partition (n - (k+1) * (3 * k + 2) / 2)) : ℤ) else 0))) =
      if n = 0 then 1 else 0 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let P := Nat.Partition.genFun (fun _ _ => (1 : ℤ))
  have hp (m : ℕ) : P.coeff m = Fintype.card (Nat.Partition m) := by
    simp [P, Nat.Partition.coeff_genFun, Finsupp.prod]
  have hs := ((PowerSeries.WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℤ).mul_right P).map
    (coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℤ n)
  have he := hs.tsum_eq
  have hprod : pentagonalSeries ℤ * P = 1 := pentagonalSeries_mul_genFun
  have hc (k : ℕ) : (-1 : ℤ⟦X⟧)^k = C ((-1 : ℤ)^k) := by simp
  rw [hprod, coeff_one, tsum_eq_sum (s := Finset.range K)] at he
  · simpa only [Function.comp_apply, hc, mul_assoc, sub_mul, coeff_C_mul, map_sub,
      coeff_X_pow_mul', hp, (pentagonal_bounds _).1, (pentagonal_bounds _).2] using he
  · intro k hk
    have hk' : K ≤ k := by simpa using hk
    have hlo := Nat.mul_le_mul hk' (show 3 * K + 1 ≤ 3 * k + 1 by omega)
    have hhi := Nat.mul_le_mul (show K ≤ k + 1 by omega) (show 3 * K + 1 ≤ 3 * k + 2 by omega)
    simp only [Function.comp_apply, hc, mul_assoc, sub_mul, coeff_C_mul, map_sub,
      coeff_X_pow_mul', (pentagonal_bounds k).1, (pentagonal_bounds k).2,
      if_neg (by omega : ¬ k * (3 * k + 1) / 2 ≤ n),
      if_neg (by omega : ¬ (k+1) * (3 * k + 2) / 2 ≤ n), sub_zero, mul_zero]

private lemma check_table {t : ℕ → ℕ} {N K : ℕ} (hK : N < (K + 1) * (3 * (K + 1) + 1) / 2)
    (ht : ∀ i : Fin (N + 1), let n := i.val
      (((List.range (K + 1)).map fun k =>
        (-1 : ℤ)^k *
        ((if k * (3 * k + 1) / 2 ≤ n then
            (t (n - k * (3 * k + 1) / 2) : ℤ) else 0) -
         (if (k+1) * (3 * k + 2) / 2 ≤ n then
            (t (n - (k+1) * (3 * k + 2) / 2) : ℤ) else 0))).sum =
        if n = 0 then 1 else 0)) :
    ∀ n ≤ N, Fintype.card (Nat.Partition n) = t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hp := euler_row n (K + 1) (lt_of_le_of_lt hn hK)
    have ht' := ht ⟨n, by omega⟩
    dsimp only at ht'
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at ht'
    have he := hp.trans ht'.symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at he
    have heq (j : ℕ) (hj : 0 < j) :
        (if j ≤ n then (Fintype.card (Nat.Partition (n-j)) : ℤ) else 0) =
        (if j ≤ n then (t (n-j) : ℤ) else 0) := by
      split
      · rw [ih (n-j) (by omega) (by omega)]
      · rfl
    have heq1 (k : ℕ) := heq ((k+1) * (3 * (k+1) + 1) / 2) (by
      have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 4 ≤ 3 * (k+1) + 1 by omega)
      omega)
    have heq2 (k : ℕ) := heq ((k+1) * (3 * k + 2) / 2) (by
      have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show 2 ≤ 3 * k + 2 by omega)
      omega)
    simp only [heq1, heq2, add_right_inj, pow_zero, one_mul, zero_mul,
      Nat.zero_div, Nat.zero_le, if_true, Nat.sub_zero, sub_left_inj, Int.natCast_inj] at he
    exact he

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

private def width : ℕ := 298
private def count : ℕ := 6812
private def terms : ℕ := 68
private def plus : ℕ := evalMask width terms plusOff
private def minus : ℕ := evalMask width terms minusOff
private def radix : ℕ := 2 ^ width

private def refineTable (depth : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i x =>
    let m := radix ^ min count (2 ^ (i + 1))
    let a := (m + (minus % m) - (plus % m)) % m
    (x * ((2 + a * x) % m)) % m) depth

private def full : ℕ := refineTable 13

private def cell (x n : ℕ) : ℕ :=
  (x >>> (width * n)) % radix

private def entry (i : ℕ) := cell full i

private def repMask : ℕ → ℕ
  | 0 => (2 ^ 8 - 1) <<< 290
  | k + 1 => let h := repMask k; h ||| (h <<< (width * 2 ^ k))

private lemma repMask_testBit (d : ℕ) :
    ∀ i < 2 ^ d, ∀ b, 290 ≤ b → b < width → (repMask d).testBit (width * i + b) = true := by
  induction d with
  | zero =>
    intro i hi b hb1 hb2
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [repMask, mul_zero, zero_add, Nat.testBit_shiftLeft, ge_iff_le, hb1, decide_true]
    have h8 : b - 290 < 8 := by unfold width at hb2; omega
    generalize b - 290 = k at h8 ⊢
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
private theorem mask_zero : full &&& repMask 13 = 0 := by
  decide +kernel

private theorem checks : ∀ i < count, entry i < 2 ^ 290 := by
  intro i hi
  have hlt_pow : i < 2 ^ 13 := by unfold count at hi; omega
  have hbit : ∀ b, 290 ≤ b → (entry i).testBit b = false := by
    intro b hb
    unfold entry cell radix
    rw [Nat.testBit_mod_two_pow]
    by_cases hbw : b < width
    · rw [decide_eq_true hbw, Bool.true_and, Nat.testBit_shiftRight]
      have hm := repMask_testBit 13 i hlt_pow b hb hbw
      have hz := congrArg (fun z => Nat.testBit z (width * i + b)) mask_zero
      rw [Nat.testBit_and, Nat.zero_testBit, hm, Bool.and_true] at hz
      exact hz
    · rw [decide_eq_false hbw, Bool.false_and]
  have hmod : entry i % 2 ^ 290 = entry i := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow]
    by_cases h : b < 290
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

private theorem counts : ∀ i ≤ 6811, Fintype.card (Nat.Partition i) = entry i := by
  have h : (∑ k ∈ range terms, radix ^ (plusOff k) * full) ≡
      1 + ∑ k ∈ range terms, radix ^ (minusOff k) * full [MOD radix ^ count] := by
    rw [radix, ← mask_eval, ← mask_eval]
    exact packed
  have hc : ∀ i < count, lane radix i full < 2 ^ 290 := by
    intro i hi
    rw [← entry_eq]
    exact checks i hi
  have hr := residue_rows (by decide +kernel : 1 < radix)
    (by decide +kernel : 1 + terms * 2 ^ 290 < radix) hc h
  refine check_table (K := 67) (by decide) ?_
  intro i
  dsimp only
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [entry_eq]
  exact hr i.val i.isLt

-- 8-way unrolled binary-split residue coverage mask
private def leaf8 (M lim off cur : ℕ) : ℕ :=
  let b0 := if off < lim then (1 : ℕ) <<< ((cur % radix) % M) else 0
  let b1 := if off + 1 < lim then (1 : ℕ) <<< (((cur >>> 298) % radix) % M) else 0
  let b2 := if off + 2 < lim then (1 : ℕ) <<< (((cur >>> 596) % radix) % M) else 0
  let b3 := if off + 3 < lim then (1 : ℕ) <<< (((cur >>> 894) % radix) % M) else 0
  let b4 := if off + 4 < lim then (1 : ℕ) <<< (((cur >>> 1192) % radix) % M) else 0
  let b5 := if off + 5 < lim then (1 : ℕ) <<< (((cur >>> 1490) % radix) % M) else 0
  let b6 := if off + 6 < lim then (1 : ℕ) <<< (((cur >>> 1788) % radix) % M) else 0
  let b7 := if off + 7 < lim then (1 : ℕ) <<< (((cur >>> 2086) % radix) % M) else 0
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

private def seenMask (M lim : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, cur => leaf8 M lim off cur
  | d + 1, off, cur =>
    if lim ≤ off then 0
    else
      let half := 8 * 2 ^ d
      let sh := width * half
      let hi := cur >>> sh
      let lo := cur - (hi <<< sh)
      seenMask M lim d off lo ||| seenMask M lim d (off + half) hi

private lemma shiftLeft_one_testBit {v r : ℕ} (h : ((1 : ℕ) <<< v).testBit r = true) : v = r := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at h
  exact decide_eq_true_eq.mp h

private lemma shift_mod_eq_lane (j cur : ℕ) : (cur >>> (width * j)) % radix = lane radix j cur := by
  rw [Nat.shiftRight_eq_div_pow, radix, pow_mul, lane]

private lemma leaf8_sound {M lim off cur r : ℕ}
    (h : (leaf8 M lim off cur).testBit r = true) :
    ∃ j < 8, off + j < lim ∧ lane radix j cur % M = r := by
  have step : ∀ (j : ℕ),
      ((if off + j < lim then (1 : ℕ) <<< (((cur >>> (width * j)) % radix) % M) else 0).testBit r = true) →
      off + j < lim ∧ lane radix j cur % M = r := by
    intro j hj
    split_ifs at hj with hlt
    · exact ⟨hlt, by rw [← shift_mod_eq_lane]; exact shiftLeft_one_testBit hj⟩
    · simp at hj
  unfold leaf8 at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · have h0' : (if off + 0 < lim then (1 : ℕ) <<< (((cur >>> (width * 0)) % radix) % M) else 0).testBit r = true := by
      simpa using h0
    exact ⟨0, by omega, step 0 h0'⟩
  · exact ⟨1, by omega, step 1 h1⟩
  · exact ⟨2, by omega, step 2 h2⟩
  · exact ⟨3, by omega, step 3 h3⟩
  · exact ⟨4, by omega, step 4 h4⟩
  · exact ⟨5, by omega, step 5 h5⟩
  · exact ⟨6, by omega, step 6 h6⟩
  · exact ⟨7, by omega, step 7 h7⟩

private lemma lane_mod_pow {b k m cur : ℕ} (hb : 0 < b) (hk : k < m) :
    lane b k (cur % b ^ m) = lane b k cur := by
  unfold lane
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ m by omega)
  have hbm : b ^ m = b ^ k * (b * b ^ t) := by rw [ht, pow_add, pow_succ]; ring
  have hdiv : cur / b ^ k = (cur % b ^ m) / b ^ k + b * (b ^ t * (cur / b ^ m)) := by
    have hsplit : cur = cur % b ^ m + b ^ k * (b * (b ^ t * (cur / b ^ m))) := by
      calc cur = cur % b ^ m + b ^ m * (cur / b ^ m) := (Nat.mod_add_div cur (b ^ m)).symm
        _ = cur % b ^ m + b ^ k * (b * (b ^ t * (cur / b ^ m))) := by rw [hbm]; ring
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_left _ _ (pow_pos hb k)]
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma lane_div_pow {b k m cur : ℕ} :
    lane b k (cur / b ^ m) = lane b (k + m) cur := by
  unfold lane
  rw [Nat.div_div_eq_div_mul, pow_add, mul_comm (b ^ m)]

private lemma sub_shift_eq_mod (cur sh : ℕ) : cur - ((cur >>> sh) <<< sh) = cur % (2 ^ sh) := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm]
  have h := Nat.mod_add_div cur (2 ^ sh)
  omega

private lemma seenMask_sound {M lim : ℕ} (d : ℕ) :
    ∀ off cur r, (seenMask M lim d off cur).testBit r = true →
      ∃ n, off ≤ n ∧ n < off + 8 * 2 ^ d ∧ n < lim ∧ lane radix (n - off) cur % M = r := by
  induction d with
  | zero =>
    intro off cur r h
    obtain ⟨j, hj8, hlim, hmod⟩ := leaf8_sound h
    refine ⟨off + j, by omega, by omega, hlim, ?_⟩
    simpa [Nat.add_sub_cancel_left] using hmod
  | succ d ih =>
    intro off cur r h
    unfold seenMask at h
    split_ifs at h with hle
    · simp at h
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      set half := 8 * 2 ^ d
      set sh := width * half
      set hi := cur >>> sh
      set lo := cur - (hi <<< sh)
      have hpow : 2 ^ sh = radix ^ half := by rw [radix, ← pow_mul]
      have hlo : lo = cur % radix ^ half := by rw [← hpow]; exact sub_shift_eq_mod cur sh
      have hhi : hi = cur / radix ^ half := by rw [← hpow]; exact Nat.shiftRight_eq_div_pow cur sh
      rcases h with hl | hr
      · obtain ⟨n, hn1, hn2, hn3, hmod⟩ := ih off lo r hl
        refine ⟨n, hn1, by rw [pow_succ]; omega, hn3, ?_⟩
        rw [hlo, lane_mod_pow (by unfold radix; positivity) (by omega)] at hmod
        exact hmod
      · obtain ⟨n, hn1, hn2, hn3, hmod⟩ := ih (off + half) hi r hr
        refine ⟨n, by omega, by rw [pow_succ]; omega, hn3, ?_⟩
        rw [hhi, lane_div_pow] at hmod
        have hidx : n - (off + half) + half = n - off := by omega
        rwa [hidx] at hmod

private def targets : List (ℕ × ℕ) := [(303, 1715), (305, 1984), (309, 2414), (315, 2168), (319, 1840), (321, 1957), (323, 2453), (325, 2486), (327, 2174), (329, 2747), (333, 2491), (335, 2634), (339, 2829), (341, 2194), (345, 2463), (351, 2067), (355, 2669), (357, 2119), (363, 2506), (365, 2881), (369, 2349), (371, 2619), (375, 3419), (377, 2303), (381, 2105), (385, 2529), (387, 2160), (391, 2596), (393, 2230), (395, 4727), (399, 2564), (403, 2082), (405, 2512), (407, 3160), (411, 2755), (413, 2632), (415, 2973), (417, 2545), (423, 2665), (425, 2892), (427, 4352), (429, 3469), (435, 3307), (437, 2194), (441, 3388), (445, 3332), (447, 2220), (451, 3773), (453, 2073), (455, 4249), (459, 2920), (465, 3679), (469, 2552), (471, 4055), (473, 3757), (475, 3336), (477, 4602), (481, 3064), (483, 3305), (485, 3878), (489, 3105), (493, 2345), (495, 4376), (497, 4740), (501, 4350), (505, 3243), (507, 2962), (511, 3099), (513, 2850), (515, 5542), (517, 3531), (519, 2769), (525, 3972), (527, 3037), (531, 3697), (533, 3222), (535, 3888), (537, 3264), (539, 3913), (543, 2832), (545, 4201), (549, 4122), (551, 3354), (553, 3811), (555, 6812), (559, 3786), (561, 4041), (565, 4908), (567, 3699), (573, 3290), (575, 4129), (579, 4301), (581, 4025), (583, 3350), (585, 5477), (589, 4210), (591, 3474), (595, 6667), (597, 4107)]

private def checkRange (lo hi : ℕ) : Bool :=
  ((targets.drop lo).take (hi - lo)).all fun p => seenMask p.1 p.2 10 0 full == (1 <<< p.1) - 1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem check_0 : checkRange 0 33 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem check_1 : checkRange 33 66 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 32000000 in
private theorem check_2 : checkRange 66 99 = true := by decide +kernel

private lemma targets_split :
    targets = (targets.drop 0).take 33 ++ (targets.drop 33).take 33 ++ (targets.drop 66).take 33 := by
  decide

private lemma targets_checked :
    ∀ p ∈ targets, seenMask p.1 p.2 10 0 full = (1 <<< p.1) - 1 := by
  intro p hp
  rw [targets_split, List.mem_append, List.mem_append] at hp
  rcases hp with (h0 | h1) | h2
  · exact beq_iff_eq.mp (List.all_eq_true.mp check_0 p h0)
  · exact beq_iff_eq.mp (List.all_eq_true.mp check_1 p h1)
  · exact beq_iff_eq.mp (List.all_eq_true.mp check_2 p h2)

private def primesInRange : List ℕ := [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]
private def allPrimePows : List ℕ := [307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

private theorem primes_ok : primesInRange.all (fun p => decide p.Prime) = true := by
  decide +kernel

private lemma mem_allPrimePows_isPrimePow {M : ℕ} (hM : M ∈ allPrimePows) : IsPrimePow M := by
  have hmem : M ∈ primesInRange ∨ M = 343 ∨ M = 361 ∨ M = 529 := by
    have hall : allPrimePows.all (fun x => (primesInRange.any fun y => y == x) || x == 343 || x == 361 || x == 529) = true := by
      decide +kernel
    have hx := List.all_eq_true.mp hall M hM
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hx
    rcases hx with (((⟨y, hy, rfl⟩) | rfl) | rfl) | rfl
    · exact Or.inl hy
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hmem with hp | rfl | rfl | rfl
  · exact (of_decide_eq_true (List.all_eq_true.mp primes_ok M hp)).isPrimePow
  · exact ⟨7, 3, (by decide : Nat.Prime 7).prime, by omega, by norm_num⟩
  · exact ⟨19, 2, (by decide : Nat.Prime 19).prime, by omega, by norm_num⟩
  · exact ⟨23, 2, (by decide : Nat.Prime 23).prime, by omega, by norm_num⟩

private theorem odd_cover :
    (List.range 603).all (fun M =>
      if 301 < M ∧ M % 2 = 1 then
        (targets.any fun p => p.1 == M && decide (p.2 ≤ 6812)) || (allPrimePows.any fun x => x == M)
      else true) = true := by
  decide +kernel

end PartitionCover602

theorem OMA.solution : OMA.R_mo_327108_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro M hlo hhi hodd hpp r hr
  have hmod : M % 2 = 1 := Nat.odd_iff.mp hodd
  have hcov := List.all_eq_true.mp PartitionCover602.odd_cover M (List.mem_range.mpr (by omega))
  simp only [hlo, hmod, and_self, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hcov
  rcases hcov with ⟨⟨M', lim⟩, hp_mem, hMeq, hlim⟩ | ⟨x, hx_mem, hxeq⟩
  · subst hMeq
    have hmask := PartitionCover602.targets_checked (M', lim) hp_mem
    have hbit : (PartitionCover602.seenMask M' lim 10 0 PartitionCover602.full).testBit r = true := by
      rw [hmask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hr
    obtain ⟨n, _, _, hnlim, hmod_eq⟩ := PartitionCover602.seenMask_sound 10 0 PartitionCover602.full r hbit
    refine ⟨n, ?_⟩
    rw [PartitionCover602.counts n (by omega), PartitionCover602.entry_eq]
    rw [Nat.sub_zero] at hmod_eq
    exact hmod_eq
  · subst hxeq; exact absurd (PartitionCover602.mem_allPrimePows_isPrimePow hx_mem) hpp
