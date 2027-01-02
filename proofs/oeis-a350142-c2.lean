import OMAStatements.S_oeis_a350142_c2
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic

open OMA.S_oeis_a350142_c2

private theorem odd_candidate (k t : Nat) : 2 * t + 1 ∣ 2 ^ k ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    cases j with
    | zero => simp at hj; omega
    | succ j => rw [pow_succ] at hj; omega
  · rintro rfl
    simp

private theorem count_double (k t : Nat) :
    count (2 ^ (k + 1)) (2 * t) = count (2 ^ k) t + if t = 0 then 0 else 1 := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    have even_candidate : 2 * (t + 1) ∣ 2 ^ (k + 1) ↔ t + 1 ∣ 2 ^ k := by
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
    rw [count, count, ih]
    have next_count : count (2 ^ k) (t + 1) =
        count (2 ^ k) t + (if t + 1 ∣ 2 ^ k then 1 else 0) := rfl
    simp only [← show 2 * (t + 1) = (2 * t + 1) + 1 by omega,
      odd_candidate, even_candidate, next_count]
    by_cases ht : t = 0 <;> simp [ht] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a350142_c2.main := by
  have h : ∀ k : Nat, tau (2 ^ k) = k + 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      unfold tau at *
      conv_lhs => arg 2; rw [pow_succ, Nat.mul_comm]
      rw [count_double, ih, if_neg (pow_ne_zero _ (by decide : (2 : Nat) ≠ 0))]
  intro k
  refine ⟨h k, ?_⟩
  dsimp only
  rw [show (2 : Nat) ^ k + 1 - 1 = 2 ^ k by simp, h k]
  simp
