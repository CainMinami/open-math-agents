import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R2.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R1.H2.R2
-- Credit: @Zauberio

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro r S x hr hcard
  have h4 : 4 ≤ 2 ^ (2 ^ (r - 1)) := by
    have h1 : 2 ≤ 2 ^ (r - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ (r - 1)) := Nat.pow_le_pow_right (by decide) h1
  have hgt1 : 1 < S.card := by omega
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp hgt1
  have hlist_ne : List.ofFn y1 ≠ List.ofFn y2 := fun h => hne (List.ofFn_injective h)
  by_cases hx1 : List.ofFn y1 = x
  · exact ⟨y2, hy2, fun h => hlist_ne (hx1.trans h.symm)⟩
  · exact ⟨y1, hy1, hx1⟩
