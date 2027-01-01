import OMAReductions.R_oeis_a274122_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a274122_R1.H2 := by
  unfold OMA.R_oeis_a274122_R1.H2
  intro P S D start step
  have even (u : ℕ) (big : 2 < u) (e : u%2=0) : P u = 0 := by
    have hp : ¬ u.Prime := fun h => by have := h.eq_two_or_odd; omega
    simp [P,hp]
  have mult (u : ℕ) (big : 3 < u) (e : 3 ∣ u) : P u = 0 := by
    have hp : ¬ u.Prime := by
      intro pr
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp e
      omega
    simp [P,hp]
  have low (n : ℕ) : D (6*n+4) = 1 + S n := by
    induction n with
    | zero =>
      have eq := step 3 le_rfl
      rw [even (3+1) (by decide) (by decide),zero_mul,add_zero,start] at eq
      simpa [S] using eq
    | succ n ih =>
      have a := step (6*n+4) (by omega)
      have b := step (6*n+5) (by omega)
      have c := step (6*n+6) (by omega)
      have d := step (6*n+7) (by omega)
      have e := step (6*n+8) (by omega)
      have f := step (6*n+9) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd] at a b c d e f
      rw [show 6*(n+1)+4=6*n+10 by omega,f,e,d,c,b,a,ih,
        even (6*n+6) (by omega) (by omega),even (6*n+8) (by omega) (by omega),
        even (6*n+10) (by omega) (by omega),mult (6*n+9) (by omega) (by omega)]
      unfold S
      rw [sum_range_succ]
      ring
  intro n
  refine ⟨low n,?_⟩
  have a := step (6*n+4) (by omega)
  rw [low n,mult (6*n+4+5) (by omega) (by omega),sub_zero] at a
  exact a

