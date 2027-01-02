import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_mo_357848 (Rep)

private lemma classify : ∀ i : Fin 151, i.val.Prime → 5 ≤ i.val → i.val % 3 = 2 →
    i.val ∈ ([11,17,23,29,53,59,71,89,101,107,113,137,149] : List ℕ) ∨ i.val = 5 ∨ i.val = 41 ∨ i.val = 47 ∨ i.val = 83 ∨ i.val = 131 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_357848_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p hi hp hl hm
  have h : p ∈ ([11,17,23,29,53,59,71,89,101,107,113,137,149] : List ℕ) ∨ p = 5 ∨ p = 41 ∨ p = 47 ∨ p = 83 ∨ p = 131 :=
    classify ⟨p,by omega⟩ hp hl hm
  rcases h with hr | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hr
  · exact Or.inr (Or.inr ⟨1, 1, by norm_num⟩)
  · exact Or.inr (Or.inl ⟨-7, 4, by norm_num⟩)
  · exact Or.inr (Or.inr ⟨4, -3, by norm_num⟩)
  · exact Or.inr (Or.inr ⟨1, 3, by norm_num⟩)
  · exact Or.inr (Or.inr ⟨4, 1, by norm_num⟩)
