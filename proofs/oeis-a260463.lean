import OMAStatements.S_oeis_a260463
import Mathlib

open OMA.S_oeis_a260463

theorem B (n : ℕ) (l : List ℕ) : ∃ k, k ∉ l ∧ Begins n (k ^ 2) := by
  have := (2 * n + 3 + l.sum).lt_pow_self (by simp : 1 < 10)
  generalize e : 10 ^ (2 * n + 3 + l.sum) = T at *
  have a := Nat.sqrt_le' ((n + 1) * T ^ 2 - 1)
  have b := Nat.lt_succ_sqrt' ((n + 1) * T ^ 2 - 1)
  have c : 0 < (n + 1) * T ^ 2 := Nat.mul_pos (by simp) (pow_pos (by lia) 2)
  generalize Nat.sqrt _ = k at *
  replace a : k ^ 2 < (n + 1) * T ^ 2 := by lia
  replace b : (n + 1) * T ^ 2 ≤ (k + 1) ^ 2 := by lia
  have d : T ≤ k + 1 := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by nlinarith)
  refine ⟨k, fun h => ?_, 2 * (2 * n + 3 + l.sum), ?_⟩
  · have := List.le_sum_of_mem h
    lia
  · rw [mul_comm 2, pow_mul, e]
    have : k < (n + 1) * T := lt_of_pow_lt_pow_left₀ 2 (by simp) (by nlinarith [Nat.zero_le (n * ((n + 1) * T ^ 2))])
    constructor <;> nlinarith [Nat.mul_le_mul_right T (by lia : 2 * n + 3 ≤ T)]

theorem P (n) : (a (n + 1) ∉ pre n ∧ Begins (n + 1) (a (n + 1) ^ 2)) ∧ pre (n + 1) = pre n ++ [a (n + 1)] ∧ ∀ k, k ∉ pre n → Begins (n + 1) (k ^ 2) → a (n + 1) ≤ k := by
  have h : a (n + 1) = sInf {k : ℕ | k ∉ pre n ∧ Begins (n + 1) (k ^ 2)} := by simp [a, pre]
  exact ⟨h ▸ Nat.sInf_mem (B (n + 1) (pre n)), by rw [h, pre], fun k p q => h ▸ Nat.sInf_le ⟨p, q⟩⟩

theorem M (n m) : m ∈ pre n ↔ ∃ i < n, a (i + 1) = m := by
  induction n with
  | zero => simp [pre]
  | succ n h =>
    rw [(P n).2.1, List.mem_append, h]
    simp [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, eq_comm]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a260463.main := by
  refine ⟨fun n h => ?_, fun i j h g e => ?_, fun m h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨j, p, -⟩ := (P n).1.2
    by_contra c
    simp_all
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' g
    have := (P i).1.1
    have := (P j).1.1
    grind [M]
  · obtain ⟨n, g⟩ := Nat.exists_eq_add_of_le' (Nat.pow_le_pow_left h 2)
    by_cases c : m ∈ pre n
    · grind [M]
    · refine ⟨n + 1, by simp, ?_⟩
      obtain ⟨j, p, -⟩ := (P n).1.2
      have := (P n).2.2 m c ⟨0, by grind⟩
      have := j.one_le_pow 10 (by simp)
      nlinarith
