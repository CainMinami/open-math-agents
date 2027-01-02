import OMAReductions.R_oeis_a260411_R1_H1_R1
import Mathlib

/-! A sieve by prime classes modulo eight for the shifted cube problem. -/

open OMA.R_oeis_a260411_R1

private lemma sq_mod_five (u : ℕ) : u^2%5 ≠ 2 := by
  rw [Nat.pow_mod]
  have h : u%5 < 5 := Nat.mod_lt _ (by decide)
  generalize u%5 = v at *
  interval_cases v <;> decide

private lemma sq_mod_eight (u : ℕ) :
    (u%2 = 1 ∧ u^2%8 = 1) ∨ (u%2 = 0 ∧ (u^2%8 = 0 ∨ u^2%8 = 4)) := by
  rw [Nat.pow_mod, show u%2 = (u%8)%2 by omega]
  have h : u%8 < 8 := Nat.mod_lt _ (by decide)
  generalize u%8 = v at *
  interval_cases v <;> decide

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a260411_R1_H1_R1.H3 := by
  intro m a b hm eqn
  have ha := sq_mod_eight a
  have hb := sq_mod_eight b
  have ha' : a = 2*(a/2)+1 := by omega
  have hb' : b = 2*(b/2) := by omega
  let y := b/2
  let z := a/2
  have he : y^2 + z*(z+1)/2 = m := by
    have ht := tri z
    change a = 2*z+1 at ha'
    change b = 2*y at hb'
    rw [ha',hb'] at eqn
    nlinarith only [ht,eqn]
  refine ⟨y,z,?_,?_,he⟩
  · by_contra! h
    have hs := sq_mod_five a
    change b = 2*y at hb'
    rw [show y = 0 by omega,mul_zero] at hb'
    rw [hb'] at eqn
    norm_num at eqn
    omega
  · by_contra! h
    rw [show z = 0 by omega] at he
    simp at he
    exact sq_mod_five y (by rw [he,hm])
