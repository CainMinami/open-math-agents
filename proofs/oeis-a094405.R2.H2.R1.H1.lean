import OMAReductions.R_oeis_a094405_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a094405_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a094405_R2_H2_R1.H1
  intro pre i y x hi
  have hy := Nat.mod_lt y (by omega : 0 < i)
  have hx := Nat.mod_lt x (by omega : 0 < i)
  have dy := Nat.mod_add_div y i
  dsimp [pre]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr
    obtain ⟨hr,he,hl⟩ := hr
    have hlt : r/2 < i := by omega
    have h : ∃ k, y = r + i*k := by
      rcases hr with rfl|rfl
      · exact ⟨y/i,dy.symm⟩
      · refine ⟨y/i-1,?_⟩
        rw [Nat.mul_sub, Nat.mul_one]
        omega
    obtain ⟨k,hk⟩ := h
    rw [show y - r/2 = r/2 + i*k by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    omega
  · rintro rfl
    refine ⟨2*(x%i),?_,by omega⟩
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨?_,by omega,by have := Nat.mod_le x i; omega⟩
    rw [Nat.add_mod x (x%i), Nat.mod_eq_of_lt hx, ← two_mul]
    by_cases b : 2*(x%i) < i
    · left
      rw [Nat.mod_eq_of_lt b]
    · right
      rw [Nat.mod_eq_sub_mod (show 2*(x%i) ≥ i by omega), Nat.mod_eq_of_lt (show 2*(x%i) - i < i by omega)]
      omega

