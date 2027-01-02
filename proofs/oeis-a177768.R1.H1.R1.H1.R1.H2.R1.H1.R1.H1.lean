import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Nat

private lemma digitStep (m : ℕ) :
    (digits 2 (2*m+1)).sum = (digits 2 m).sum + 1 ∧
    (digits 2 (2*m)).sum = (digits 2 m).sum := by
  constructor
  · rw [digits_def' (by decide : 1 < 2) (by omega : 0 < 2*m+1)]
    rw [List.sum_cons, show (2*m+1)%2 = 1 by omega,show (2*m+1)/2 = m by omega,add_comm]
  · by_cases h : m = 0
    · simp [h]
    rw [digits_def' (by decide : 1 < 2) (by omega : 0 < 2*m)]
    rw [List.sum_cons,show (2*m)%2 = 0 by omega,show (2*m)/2 = m by omega,zero_add]

private lemma blockWeight (n x : ℕ) (hx : x+1 = 2^n) : (digits 2 x).sum = n := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [pow_succ] at hx
    have he : x = 2*(x/2)+1 := by omega
    rw [he,(digitStep _).1,ih _ (by omega)]

private lemma holeWeight (n j x : ℕ) (hj : j ≤ n) (he : x + 2^j + 1 = 2^(n+1)) :
    (digits 2 x).sum = n := by
  induction n generalizing j x with
  | zero =>
    have hj0 : j = 0 := by omega
    subst j
    norm_num at he
    simp [show x = 0 by omega]
  | succ n ih =>
    rw [pow_succ 2 (n+1)] at he
    cases j with
    | zero =>
      rw [pow_zero] at he
      have hx : x = 2*(x/2) := by omega
      rw [hx,(digitStep _).2]
      exact blockWeight _ _ (by omega)
    | succ j =>
      rw [pow_succ 2 j] at he
      have hx : x = 2*(x/2)+1 := by omega
      rw [hx,(digitStep _).1,ih j _ (by omega) (by omega)]

private lemma buildCandidate (N j : ℕ) (hj : j < N) :
    ∃ x : ℕ, x + 2^j + 1 = 2^N ∧ (digits 2 x).sum = N-1 := by
  have hh : 2^j < 2^N := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
  let x := 2^N - 2^j - 1
  have he : x + 2^j + 1 = 2^N := by unfold x; omega
  refine ⟨x,he,holeWeight _ j _ (by omega) ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)]

theorem OMA.solution : OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := buildCandidate
