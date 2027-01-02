import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Identify the leading block via the logarithm. The logarithm conversion
uses the same floor argument as worker f in the A241299 checkpoint. -/

namespace OMA.P_A339624_reflect

lemma block (m t a : ℕ) (hm : 0 < m) (ht : 1 ≤ t)
    (ht' : t ≤ Nat.log 10 m + 1) (ha : m / 10^(Nat.log 10 m + 1-t) = a) :
    Real.logb 10 a ≤ Int.fract (Real.logb 10 m) + (t : ℝ) - 1 ∧
    Int.fract (Real.logb 10 m) + (t : ℝ) - 1 < Real.logb 10 ((a:ℝ)+1) := by
  let b := Nat.log 10 m + 1-t
  have hb : (1 : ℝ) < 10 := by norm_num
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : Int.fract (Real.logb 10 m) + (t:ℝ) - 1 = Real.logb 10 m - (b:ℝ) := by
    have hfloor : ⌊Real.logb 10 m⌋₊ = Nat.log 10 m := by
      simpa using Real.natFloor_logb_natCast 10 m
    unfold Int.fract b
    rw [← Int.natCast_floor_eq_floor (Real.logb_nonneg hb hm'), Int.cast_natCast,hfloor,
      Nat.cast_sub ht',Nat.cast_add,Nat.cast_one]
    ring
  have hk : 10^b ≤ m := (Nat.pow_le_pow_right (by decide)
    (show b ≤ Nat.log 10 m by unfold b; omega)).trans (Nat.pow_log_le_self 10 hm.ne')
  have hap : 0 < a := by rw [← ha]; exact Nat.div_pos hk (by positivity)
  have hap' : 0 < (a:ℝ) := by exact_mod_cast hap
  have hmul (d : ℝ) (hd : 0 < d) : Real.logb 10 (d * 10^b) = Real.logb 10 d + b := by
    have hl : Real.logb 10 10 = 1 := div_self (Real.log_pos hb).ne'
    rw [Real.logb_mul hd.ne' (by positivity), Real.logb_pow, hl, mul_one]
  rw [he,le_sub_iff_add_le,sub_lt_iff_lt_add,← hmul _ hap',← hmul _ (by positivity),
    Real.logb_le_logb hb (by positivity) (by positivity),
    Real.logb_lt_logb_iff hb (by positivity) (by positivity)]
  have h : a * 10^b ≤ m ∧ m < (a+1) * 10^b := by
    rw [← Nat.le_div_iff_mul_le (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity)]
    change m / 10^b = a at ha
    omega
  exact_mod_cast h

lemma width (k : ℕ) (hk : 40 < k) : 2*(Nat.log 10 k+2) ≤ k := by
  have low : 1 ≤ Nat.log 10 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have h (i : ℕ) (hi : 1 ≤ i) : 2*(i+2) ≤ 10^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  exact (h _ low).trans (Nat.pow_log_le_self 10 (by omega))

end OMA.P_A339624_reflect

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k hn hk
  have hm : 0 < n^k := by positivity
  have hx : (k:ℝ)*Real.logb 10 n = Real.logb 10 (↑(n^k) : ℝ) := by
    rw [Nat.cast_pow,Real.logb_pow]
  have hl := Nat.length_digits 10 (n^k) (by decide) hm.ne'
  have hw := OMA.P_A339624_reflect.width k hk
  have hne : k ≤ Nat.log 10 (n^k) :=
    (Nat.le_log_iff_pow_le (by decide) hm.ne').mpr (Nat.pow_le_pow_left hn k)
  have hf : ⌊Real.logb 10 (↑(n^k) : ℝ)⌋₊ = Nat.log 10 (n^k) := by
    simpa using Real.natFloor_logb_natCast 10 (n^k)
  dsimp only
  rw [hx,hf,hl]
  refine ⟨rfl,by omega,?_⟩
  intro a ha
  exact OMA.P_A339624_reflect.block (n^k) _ a hm (by omega) (by omega) ha

