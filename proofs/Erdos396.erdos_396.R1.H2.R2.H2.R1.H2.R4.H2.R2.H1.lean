import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro n
  have bits : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 1 = l.sum := by
    intro l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.forall_mem_cons] at h
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      all_goals simp [ih h.2, add_comm]
  have k : n ≤ 2 * n := by omega
  have legendre := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) k
  have kummer := Nat.factorization_choose Nat.prime_two k (Nat.lt_succ_self _)
  rw [Nat.factorization_def _ Nat.prime_two] at kummer
  rw [kummer, show 2 * n - n = n by omega] at legendre
  rw [bits _ fun x hx => Nat.digits_lt_base one_lt_two hx]
  have d : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
    obtain rfl | h := Nat.eq_zero_or_pos n
    · rfl
    · simp [Nat.digits_base_mul one_lt_two h]
  rw [d, show 2 - 1 = 1 from rfl, one_mul, Nat.add_sub_cancel] at legendre
  rw [← legendre]
  simp only [two_mul (_ % _)]
  rfl
