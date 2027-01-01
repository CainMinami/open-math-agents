import OMAReductions.R_mo_476702_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- A single gcd handles all primes in the interval simultaneously.
open Finset

private def partialSum : ℕ → ℕ
  | 0 => 0
  | n+1 => partialSum n + (n+1).factorial

private lemma sum_eq_partial (n : ℕ) :
    ∑ k ∈ Icc 1 n, k.factorial = partialSum n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, partialSum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma certificate : Nat.gcd (partialSum 1200) (Nat.factorial 1200) = 99 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp n _ hn hd _
  have stable (m : ℕ) (hm : p ≤ m) : p ∣ partialSum m ↔ p ∣ partialSum p := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [partialSum, Nat.dvd_add_left (Nat.dvd_factorial hp.pos (by omega)), ih]
  rw [sum_eq_partial, stable n (by omega), ← stable 1200 hi] at hd
  have h := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hi)
  rw [certificate] at h
  exact False.elim (by have := Nat.le_of_dvd (by decide : 0 < 99) h; omega)

