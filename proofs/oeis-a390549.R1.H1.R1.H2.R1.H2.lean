import OMAReductions.R_oeis_a390549_R1_H1_R1_H2_R1
import Mathlib

open Finset Filter Real
namespace AbelLower

lemma log_step {x : ℝ} (hx : 1 < x) :
    log (x+1) - log x ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  rw [← log_div (by positivity) hx0.ne']
  have e : (x+1)/x = 1+1/x := by field_simp
  rw [e]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + 1/x by positivity)]

lemma slope {x : ℝ} (hx : 1 < x) :
    log (log (x+1)) - log (log x) ≤ 1/(x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hr := log_pos (show 1 < x+1 by linarith)
  rw [← log_div hr.ne' hl.ne']
  apply (log_le_sub_one_of_pos (div_pos hr hl)).trans
  rw [← div_div, sub_le_iff_le_add]
  apply (div_le_iff₀ hl).mpr
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul]
  linarith [log_step hx]


lemma incr {x S d : ℝ} (hx : 1 < x) (hd : 0 < d) (hs : d*x/log x ≤ S) :
    d/2 * (log (log (x+1)) - log (log x)) ≤ S/x - S/(x+1) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  calc
    _ ≤ d/2 * (1/(x*log x)) := mul_le_mul_of_nonneg_left (slope hx) (by positivity)
    _ ≤ d*x/log x / (x*(x+1)) := by
      field_simp
      nlinarith
    _ ≤ S / (x*(x+1)) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp; ring

end AbelLower

theorem OMA.solution : OMA.R_oeis_a390549_R1_H1_R1_H2_R1.H2 := by
  intro f hf d hd m hm counts A
  let S := fun n : ℕ => ∑ b ∈ Icc 2 n, f b
  let T := fun n : ℕ => ∑ b ∈ Icc 2 n, f b / b
  let B := T m - S m / m - d/2 * log (log m)
  have lower : ∀ n ≥ m, B + d/2 * log (log n) ≤ T n - S n / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => unfold B; linarith
    | succ k hk ih =>
      have ll : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
      have step := AbelLower.incr (S:=S k) ll hd (counts k hk)
      have ss : S (k+1) = S k + f (k+1) := by
        unfold S; rw [sum_Icc_succ_top (by omega : 2 ≤ k+1)]
      have tt : T (k+1) = T k + f (k+1) / ↑(k+1:ℕ) := by
        unfold T; rw [sum_Icc_succ_top (by omega : 2 ≤ k+1)]
      rw [ss, tt, add_div]
      push_cast
      linarith
  have t : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (eventually_ge_atTop ((A-B)/(d/4))))
  refine ⟨max m N,fun n hn => ?_⟩
  have one := lower n (by omega)
  have two := (div_le_iff₀ (by positivity : 0 < d/4)).mp (hN n (by omega))
  have ns : 0 ≤ S n / n := div_nonneg (sum_nonneg fun i _ => hf i) (by positivity)
  change A + d/4 * log (log n) ≤ T n
  linarith

