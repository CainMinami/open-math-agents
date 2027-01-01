import OMAStatements.S_mo_65029_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open OMA.S_mo_65029_c2

namespace EgoroffIntervals

private lemma positive (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 < 1 + (n : ℝ) * x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) hx)

private lemma test (m k : ℕ) (x : ℝ) :
    level m k x ↔ 0 ≤ x ∧ x ≤ 1 ∧ (start m k : ℝ) * x ≤ k := by
  have hk : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  constructor
  · rintro ⟨hx,hx',i,hi,hit⟩
    have h := (one_div_le_one_div hk (positive i x hx)).mp hit
    exact ⟨hx,hx', (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hx).trans (by linarith)⟩
  · rintro ⟨hx,hx',h⟩
    exact ⟨hx,hx',start m k,le_rfl,(one_div_le_one_div hk (positive _ x hx)).mpr (by linarith)⟩

private lemma zeroLevel (m : ℕ) (x : ℝ) : level m 0 x ↔ x = 0 := by
  rw [test]
  simp only [start, Nat.cast_one, one_mul, Nat.cast_zero]
  constructor
  · rintro ⟨h,_,h'⟩
    exact le_antisymm h' h
  · rintro rfl
    exact ⟨le_rfl,zero_le_one,le_rfl⟩

private lemma scale (m : ℕ) : 1 ≤ 8 * ((m : ℝ)+1) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma interval (m k : ℕ) (x : ℝ) :
    level m (k+1) x ↔ 0 ≤ x ∧ x ≤ 1 / (2^k * (8 * ((m : ℝ)+1))) := by
  have hk : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have big : 1 ≤ (2:ℝ)^k * (8 * ((m : ℝ)+1)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (scale m)
  have hp := zero_lt_one.trans_le big
  rw [test, start]
  push_cast
  rw [le_div_iff₀' hp, mul_assoc]
  constructor
  · rintro ⟨hx,_,h⟩
    exact ⟨hx, le_of_mul_le_mul_left (by simpa only [mul_one] using h) hk⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx, le_trans (by simpa using mul_le_mul_of_nonneg_right big hx) h,
      by simpa using mul_le_mul_of_nonneg_left h hk.le⟩

private lemma unionEq (m : ℕ) (x : ℝ) :
    exceptional m x ↔ 0 ≤ x ∧ x ≤ 1 / (8 * ((m : ℝ)+1)) := by
  have hp := zero_lt_one.trans_le (scale m)
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      rw [(zeroLevel m x).mp h]
      exact ⟨le_rfl, (div_pos zero_lt_one hp).le⟩
    | succ k =>
      obtain ⟨hx,h'⟩ := (interval m k x).mp h
      exact ⟨hx,h'.trans (one_div_le_one_div_of_le hp
        (le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))))⟩
  · intro h
    exact ⟨1,(interval m 0 x).mpr (by simpa using h)⟩

end EgoroffIntervals

open EgoroffIntervals

theorem OMA.solution : type_of% @OMA.S_mo_65029_c2.main := by
  refine ⟨zeroLevel, interval, unionEq, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      have hx := ((unionEq 0 x).mp (h 0)).1
      by_contra hne
      have hp := lt_of_le_of_ne hx (Ne.symm hne)
      obtain ⟨m,hm⟩ := exists_nat_gt (1 / x)
      have hm' := (div_lt_iff₀ hp).mp hm
      have h' := (le_div_iff₀' (zero_lt_one.trans_le (scale m))).mp
        ((unionEq m x).mp (h m)).2
      linarith
    · rintro rfl m
      exact ⟨0,(zeroLevel m 0).mpr rfl⟩
  · intro E
    constructor
    · intro h
      obtain ⟨N,hN⟩ := h (1/2) (by norm_num)
      refine ⟨N, fun x hx => ?_⟩
      have hhit := (interval N 0 x).mpr (by simpa using (unionEq N x).mp hx)
      obtain ⟨hx,hx',i,hi,hval⟩ := hhit
      norm_num [start] at hi hval
      by_contra hn
      exact (not_le.mpr (hN i (by omega) x hx hx' hn)) (hval.trans (le_abs_self _))
    · rintro ⟨m,hm⟩ ε hε
      let δ := 1 / (8 * ((m : ℝ)+1))
      have hd : 0 < δ := div_pos zero_lt_one (zero_lt_one.trans_le (scale m))
      obtain ⟨N,hN⟩ := exists_nat_gt ((1 / ε) / δ)
      refine ⟨N, fun i hi x hx _ hn => ?_⟩
      have hd' : δ < x := lt_of_not_ge (fun h => hn (hm x ((unionEq m x).mpr ⟨hx,h⟩)))
      have hmul := mul_le_mul (show (N : ℝ) ≤ i from Nat.cast_le.mpr hi) hd'.le hd.le
        (Nat.cast_nonneg _)
      unfold profile
      rw [abs_of_pos (div_pos zero_lt_one (positive i x hx)), div_lt_iff₀' (positive i x hx)]
      exact (div_lt_iff₀ hε).mp (show (1 : ℝ) / ε < 1 + (i : ℝ)*x by linarith [(div_lt_iff₀ hd).mp hN])
