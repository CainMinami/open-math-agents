import OMAReductions.R_oeis_a251239_c2_R1
import Mathlib

open OMA.S_oeis_a251239_c2

lemma next_eq (L : List ℕ) {m : ℕ}
    (hm : m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧ 1 < Nat.gcd (L.dropLast.getLastD 0) m)
    (hmin : ∀ k < m,
      ¬ (k ∉ L ∧ Nat.gcd (L.getLastD 0) k = 1 ∧ 1 < Nat.gcd (L.dropLast.getLastD 0) k)) :
    next L = m := by
  rw [next]
  apply le_antisymm
  · exact csInf_le' hm
  · rw [le_csInf_iff'' ⟨m, hm⟩]
    intro k hk
    by_contra hlt
    exact hmin k (lt_of_not_ge hlt) hk

lemma extend (n : ℕ) (L : List ℕ) (h : rowList n = L) (m : ℕ) (hm : next L = m) :
    rowList (n + 1) = L ++ [m] := by
  simp [rowList, h, hm]

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1.H1 := by
  have R0 : rowList 0 = [1, 2, 3] := rfl
  have N4 : next [1, 2, 3] = 4 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R1 : rowList 1 = [1, 2, 3, 4] := extend 0 _ R0 4 (by simpa [R0] using N4)
  have N9 : next [1, 2, 3, 4] = 9 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R2 : rowList 2 = [1, 2, 3, 4, 9] := extend 1 _ R1 9 (by simpa [R1] using N9)
  have N8 : next [1, 2, 3, 4, 9] = 8 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R3 : rowList 3 = [1, 2, 3, 4, 9, 8] := extend 2 _ R2 8 (by simpa [R2] using N8)
  have N15 : next [1, 2, 3, 4, 9, 8] = 15 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R4 : rowList 4 = [1, 2, 3, 4, 9, 8, 15] := extend 3 _ R3 15 (by simpa [R3] using N15)
  have N14 : next [1, 2, 3, 4, 9, 8, 15] = 14 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R5 : rowList 5 = [1, 2, 3, 4, 9, 8, 15, 14] := extend 4 _ R4 14 (by simpa [R4] using N14)
  have N5 : next [1, 2, 3, 4, 9, 8, 15, 14] = 5 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R6 : rowList 6 = [1, 2, 3, 4, 9, 8, 15, 14, 5] := extend 5 _ R5 5 (by simpa [R5] using N5)
  have N6 : next [1, 2, 3, 4, 9, 8, 15, 14, 5] = 6 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R7 : rowList 7 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6] := extend 6 _ R6 6 (by simpa [R6] using N6)
  have N25 : next [1, 2, 3, 4, 9, 8, 15, 14, 5, 6] = 25 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R8 : rowList 8 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25] := extend 7 _ R7 25 (by simpa [R7] using N25)
  have N12 : next [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25] = 12 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R9 : rowList 9 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12] :=
    extend 8 _ R8 12 (by simpa [R8] using N12)
  have N35 : next [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12] = 35 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R10 : rowList 10 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35] :=
    extend 9 _ R9 35 (by simpa [R9] using N35)
  have N16 : next [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35] = 16 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R11 : rowList 11 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16] :=
    extend 10 _ R10 16 (by simpa [R10] using N16)
  have N7 : next [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16] = 7 := by
    apply next_eq
    · decide
    · intro k hk; interval_cases k <;> decide
  have R12 : rowList 12 = [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7] :=
    extend 11 _ R11 7 (by simpa [R11] using N7)
  have y1 : Y 1 = 1 := by simp [Y, R1]
  have y2 : Y 2 = 2 := by simp [Y, R2]
  have y3 : Y 3 = 3 := by simp [Y, R3]
  have y4 : Y 4 = 4 := by simp [Y, R4]
  have y5 : Y 5 = 9 := by simp [Y, R5]
  have y6 : Y 6 = 8 := by simp [Y, R6]
  have y7 : Y 7 = 15 := by simp [Y, R7]
  have y8 : Y 8 = 14 := by simp [Y, R8]
  have y9 : Y 9 = 5 := by simp [Y, R9]
  have y10 : Y 10 = 6 := by simp [Y, R10]
  have y11 : Y 11 = 25 := by simp [Y, R11]
  have y12 : Y 12 = 12 := by simp [Y, R12]
  have len12 : (rowList 12).length = 15 := by simp [R12]
  have y13 : Y 13 = 35 := by
    have e : rowList 13 = rowList 12 ++ [next (rowList 12)] := by simp [rowList]
    have h : 12 < (rowList 12).length := by simp [len12]
    simp [Y, e, List.getD_append _ _ _ _ h, R12]
  have y14 : Y 14 = 16 := by
    have e13 : rowList 13 = rowList 12 ++ [next (rowList 12)] := by simp [rowList]
    have e14 : rowList 14 = rowList 13 ++ [next (rowList 13)] := by simp [rowList]
    have h13 : 13 < (rowList 13).length := by simp [e13, len12]
    have h12 : 13 < (rowList 12).length := by simp [len12]
    simp [Y, e14, List.getD_append _ _ _ _ h13, e13, List.getD_append _ _ _ _ h12, R12]
  have y15 : Y 15 = 7 := by
    have e13 : rowList 13 = rowList 12 ++ [next (rowList 12)] := by simp [rowList]
    have e14 : rowList 14 = rowList 13 ++ [next (rowList 13)] := by simp [rowList]
    have e15 : rowList 15 = rowList 14 ++ [next (rowList 14)] := by simp [rowList]
    have h14 : 14 < (rowList 14).length := by simp [e14, e13, len12]
    have h13 : 14 < (rowList 13).length := by simp [e13, len12]
    have h12 : 14 < (rowList 12).length := by simp [len12]
    simp [Y, e15, List.getD_append _ _ _ _ h14, e14, List.getD_append _ _ _ _ h13,
      e13, List.getD_append _ _ _ _ h12, R12]
  refine ⟨y1, y2, y3, y9, y15, ?_⟩
  intro i hi hi15 hp
  interval_cases i
  · rw [y1] at hp; exact absurd hp (by decide)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [y4] at hp; exact absurd hp (by decide)
  · rw [y5] at hp; exact absurd hp (by decide)
  · rw [y6] at hp; exact absurd hp (by decide)
  · rw [y7] at hp; exact absurd hp (by decide)
  · rw [y8] at hp; exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [y10] at hp; exact absurd hp (by decide)
  · rw [y11] at hp; exact absurd hp (by decide)
  · rw [y12] at hp; exact absurd hp (by decide)
  · rw [y13] at hp; exact absurd hp (by decide)
  · rw [y14] at hp; exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr rfl))
