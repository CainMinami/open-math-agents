import OMAStatements.S_oeis_a267941
import Mathlib

open OMA.S_oeis_a267941 PowerSeries

theorem re (l c r : Bool) : Nat.testBit 253 (4 * l.toNat + 2 * c.toNat + r.toNat) = (l || c || !r) := by
  cases l <;> cases c <;> cases r <;> decide

theorem st (k : ℕ) (x : ℤ) : state 253 (k + 2) x := by
  induction k generalizing x with
  | zero =>
    show step 253 (step 253 (state 253 0)) x
    simp [step, re, state]
    omega
  | succ k ih =>
    show step 253 (state 253 (k + 2)) x
    simp [step, ih]; decide

theorem ae (k : ℕ) : (a (k + 2) : ℤ) + 1 = 2 ^ (2 * (k + 2) + 1) := by
  unfold a rowValue
  rw [funext (st k)]
  simpa using geom_sum_mul_add (1 : ℤ) (2 * (k + 2) + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a267941.main := by
  have r : ∀ m, (a (m + 4) : ℤ) = 5 * a (m + 3) - 4 * a (m + 2) := fun m => by
    linear_combination ae (m + 2) - 5 * ae (m + 1) + 4 * ae m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using r m
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [A,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide +kernel
  have h := r m
  qify at h
  linarith
