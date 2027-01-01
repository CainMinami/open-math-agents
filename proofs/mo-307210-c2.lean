import OMAStatements.S_mo_307210_c2
import Mathlib.Init

open OMA.S_mo_307210_c2

theorem OMA.solution : type_of% @OMA.S_mo_307210_c2.main := by
  intro p q hp hq
  have bounds (h : p * q ≤ 2 * p + 2 * q) : p ≤ 6 ∧ q ≤ 6 := by
    have h1 := Nat.le_mul_of_pos_left (q - 2) (by omega : 0 < p - 2)
    have h2 := Nat.le_mul_of_pos_right (p - 2) (by omega : 0 < q - 2)
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub] at h1 h2
    omega
  constructor
  · constructor
    · intro he
      obtain ⟨hp6, hq6⟩ := bounds (Nat.le_of_eq he)
      have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · constructor
    · intro he
      obtain ⟨hp6, hq6⟩ := bounds (Nat.le_of_lt he)
      have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> omega
