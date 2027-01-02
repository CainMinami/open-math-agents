import OMAReductions.R_oeis_a062527_R1_H1_R1
import Mathlib

/-! Local separation for collisions in Pascal's triangle. -/

open OMA.R_oeis_a062527_R1

open Real

namespace PascalSlopes

lemma ln_le {a b : ℕ} (h : 0 < a) (hab : a ≤ b) : log (a:ℝ) ≤ log (b:ℝ) :=
  log_le_log (by positivity) (by exact_mod_cast hab)

lemma ln_lt {a b : ℕ} (h : 0 < a) (hab : a < b) : log (a:ℝ) < log (b:ℝ) :=
  log_lt_log (by positivity) (by exact_mod_cast hab)

lemma ratios {a b i j : ℕ} (h : i ≤ j) (hja : j < a) (hab : a ≤ b) :
    log (b:ℝ) - log ((b-i:ℕ):ℝ) ≤ log (a:ℝ) - log ((a-j:ℕ):ℝ) := by
  have hp : 0 < b*(a-j) := Nat.mul_pos (by omega) (by omega)
  have he : b*(a-j) ≤ a*(b-i) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm b a]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul hab h) _
  have hc := ln_le hp he
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hi : 0 < b-i := by omega
  have hj : 0 < a-j := by omega
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hc
  linarith

lemma inc_row {a i : ℕ} (hi : i ≤ a) :
    log ((a+1).choose i : ℝ) - log (a.choose i : ℝ) =
    log ((a+1:ℕ):ℝ) - log ((a+1-i:ℕ):ℝ) := by
  have h1 := Nat.choose_pos hi
  have h2 := Nat.choose_pos (show i ≤ a+1 by omega)
  have h3 : 0 < a+1-i := by omega
  have he := congrArg (fun t : ℕ => log (t:ℝ)) (Nat.choose_mul_succ_eq a i)
  simp only [Nat.cast_mul] at he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
  linarith

lemma inc_col {n i : ℕ} (hi : i < n) :
    log (n.choose (i+1) : ℝ) - log (n.choose i : ℝ) =
    log ((n-i:ℕ):ℝ) - log ((i+1:ℕ):ℝ) := by
  have h1 := Nat.choose_pos hi.le
  have h2 := Nat.choose_pos (show i+1 ≤ n by omega)
  have h3 : 0 < n-i := by omega
  have he := congrArg (fun t : ℕ => log (t:ℝ)) (Nat.choose_succ_right_eq n i)
  simp only [Nat.cast_mul] at he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
  linarith

lemma span (a b : ℕ) (h : a ≤ b) (f : ℕ → ℝ) (l u : ℝ)
    (hu : ∀ i, a ≤ i → i < b → l ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ u) :
    ((b-a:ℕ):ℝ)*l ≤ f b - f a ∧ f b - f a ≤ ((b-a:ℕ):ℝ)*u := by
  induction h with
  | refl => simp
  | @step b h ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi hi' => hu i hi (by omega))
    obtain ⟨h3,h4⟩ := hu b h (by omega)
    rw [Nat.succ_sub h, Nat.cast_succ]
    constructor <;> linarith

end PascalSlopes

open PascalSlopes

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a062527_R1_H1_R1.H1 := by
  intro r j n k hj hjk hk hnr he
  dsimp only
  obtain ⟨hl,hu⟩ := span n r hnr (fun t => log (t.choose j : ℝ))
    (log (r:ℝ) - log ((r-j:ℕ):ℝ)) (log (n:ℝ) - log ((n-k:ℕ):ℝ)) (by
      intro t ht htr
      rw [inc_row (by omega)]
      exact ⟨ratios le_rfl (by omega) (by omega),ratios hjk.le (by omega) (by omega)⟩)
  obtain ⟨cl,cu⟩ := span j k hjk.le (fun i => log (n.choose i : ℝ))
    (log ((n-k+1:ℕ):ℝ) - log (k:ℝ)) (log ((r-j:ℕ):ℝ) - log ((j+1:ℕ):ℝ)) (by
      intro i hi hik
      rw [inc_col (by omega)]
      exact ⟨sub_le_sub (ln_le (by omega) (by omega)) (ln_le (by omega) (by omega)),
        sub_le_sub (ln_le (by omega) (by omega)) (ln_le (by omega) (by omega))⟩)
  rw [he] at hl hu
  have hpos : 0 < ((k-j:ℕ):ℝ) := by exact_mod_cast (show 0 < k-j by omega)
  have hleft := hl.trans cu
  have hright := cl.trans hu
  have hlarge := mul_lt_mul_of_pos_left
    (ln_lt hj (Nat.lt_succ_self j)) hpos
  have hlast := mul_lt_mul_of_pos_left
    (ln_lt (show 0 < n-k by omega) (Nat.lt_succ_self (n-k))) hpos
  have hfin : ((k-j:ℕ):ℝ)*(log ((n-k:ℕ):ℝ) - log (k:ℝ)) <
      ((r-n:ℕ):ℝ)*(log (n:ℝ) - log ((n-k:ℕ):ℝ)) := by linarith
  refine ⟨?_, by linarith, hfin⟩
  by_contra! hh
  rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, zero_mul] at hfin
  exact hfin.not_ge (mul_nonneg hpos.le (sub_nonneg.mpr (ln_le (by omega) (by omega))))
