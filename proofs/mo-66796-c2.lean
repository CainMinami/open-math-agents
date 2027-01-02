import OMAStatements.S_mo_66796_c2
import Mathlib.Init

open OMA.S_mo_66796_c2

theorem OMA.solution : type_of% @OMA.S_mo_66796_c2.main := by
  intro n x y hn hlo hhi
  unfold cubic
  constructor
  · intro h
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases hy with rfl | rfl | rfl
    · have he : x * (x - 1) * (x + n + 1) = 0 := by grind
      rw [Int.mul_eq_zero, Int.mul_eq_zero] at he
      omega
    · have hd : x ∣ 1 := ⟨x ^ 2, by grind⟩
      have hx := Int.le_of_dvd (by decide : (0 : Int) < 1) (Int.natAbs_dvd.mpr hd)
      have hcases : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> grind
    · have hd : x ∣ 2 := ⟨(x + 1) * (x - n - 1), by grind⟩
      have hx := Int.le_of_dvd (by decide : (0 : Int) < 2) (Int.natAbs_dvd.mpr hd)
      have hcases : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> grind
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> grind
