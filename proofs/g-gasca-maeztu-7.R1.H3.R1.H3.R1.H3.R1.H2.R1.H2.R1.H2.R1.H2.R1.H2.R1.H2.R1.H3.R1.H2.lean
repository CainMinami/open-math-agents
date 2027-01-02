import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of GapH3.R1.H2 (`three_of_cap_flat`)
-/

open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro X line cap flat F hF hcard
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha := hF a (by simp)
  have hb := hF b (by simp)
  have hc := hF c (by simp)
  have ca := cap a ha
  have cb := cap b hb
  have cc := cap c hc
  have hbu : ({a, b, c} : Finset (Finset (ℝ × ℝ))).biUnion id = a ∪ (b ∪ c) := by
    ext x; simp [or_assoc]
  rw [hbu]
  by_cases hs : a.card = 7 ∧ b.card = 7 ∧ c.card = 7
  · rcases hs with ⟨a7, b7, c7⟩
    have hnd : ¬ Disjoint a b ∨ ¬ Disjoint a c ∨ ¬ Disjoint b c := by
      by_contra h
      push Not at h
      exact flat a b c ha hb hc a7 b7 c7 h.1 h.2.1 h.2.2
    rcases hnd with h1 | h2 | h3
    · have hpos : 1 ≤ (a ∩ b).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h1)
      have hu1 := Finset.card_union_add_card_inter a b
      have hu2 := Finset.card_union_le (a ∪ b) c
      rw [← union_assoc]; omega
    · have hpos : 1 ≤ (a ∩ c).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h2)
      have hu1 := Finset.card_union_add_card_inter a c
      have hu2 := Finset.card_union_le (a ∪ c) b
      have hcomm : a ∪ (b ∪ c) = (a ∪ c) ∪ b := by ext x; simp [or_left_comm, or_comm]
      rw [hcomm]; omega
    · have hpos : 1 ≤ (b ∩ c).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h3)
      have hu1 := Finset.card_union_add_card_inter b c
      have hu2 := Finset.card_union_le a (b ∪ c)
      omega
  · have hu1 := Finset.card_union_le a (b ∪ c)
    have hu2 := Finset.card_union_le b c
    omega
