import OMAReductions.R_oeis_a171749_R2_H1_R1
import Mathlib

open Finset

private lemma period_bound {d : ℕ} (hd : 0 < d) {f : ℕ → ℝ}
    (hp : ∀ k, f (k+d) = f k) (hz : (∑ k ∈ range d, f k) = 0)
    (hb : ∀ k, |f k| ≤ 1) (n : ℕ) : |∑ k ∈ range n, f k| ≤ (d : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · calc
        _ ≤ ∑ k ∈ range n, |f k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => hb k
        _ = (n : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast hn.le
    · have he : (∑ k ∈ range n, f k) = ∑ k ∈ range (n-d), f k := by
        conv_lhs => rw [show n = d + (n-d) by omega, sum_range_add, hz, zero_add]
        exact sum_congr rfl fun k _ => by rw [Nat.add_comm, hp]
      rw [he]
      exact ih (n-d) (by omega)

private lemma weighted_bound (f w : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hp : ∀ n, |∑ k ∈ range n, f k| ≤ D)
    (hw : Monotone w) (h0 : ∀ k, 0 ≤ w k) (n : ℕ) :
    |(∑ k ∈ range n, f k * w k) - (∑ k ∈ range n, f k) * w n| ≤ D * w n := by
  induction n with
  | zero => simpa using mul_nonneg hD (h0 0)
  | succ n ih =>
    have hs := hw (Nat.le_succ n)
    have h := mul_le_mul_of_nonneg_right (hp (n+1)) (sub_nonneg.mpr hs)
    rw [sum_range_succ] at h
    rw [sum_range_succ, sum_range_succ]
    apply abs_le.mpr
    have a := (abs_le.mp ih).1
    have b := (abs_le.mp ih).2
    have c := mul_le_mul_of_nonneg_right (neg_le_abs ((∑ k ∈ range n, f k) + f n))
      (sub_nonneg.mpr hs)
    have e := mul_le_mul_of_nonneg_right (le_abs_self ((∑ k ∈ range n, f k) + f n))
      (sub_nonneg.mpr hs)
    constructor <;> linarith only [a,b,c,e,h]

theorem OMA.solution : OMA.R_oeis_a171749_R2_H1_R1.H1 := by
  intro d hd f w hp hz hb hw h0 n
  have hs := period_bound hd hp hz hb
  have a := weighted_bound f w d (by positivity) hs hw h0 n
  have b : |(∑ k ∈ range n, f k) * w n| ≤ d * w n := by
    rw [abs_mul, abs_of_nonneg (h0 n)]
    exact mul_le_mul_of_nonneg_right (hs n) (h0 n)
  rw [abs_le] at a b ⊢
  constructor <;> linarith
