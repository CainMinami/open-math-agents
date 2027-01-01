import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_mo_357848 (Rep)

private lemma classify : ∀ i : Fin 301, 150 < i.val → i.val.Prime → 5 ≤ i.val → i.val % 3 = 2 →
    i.val ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ) ∨ i.val = 173 ∨ i.val = 227 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p lo hi hp hl hm
  have h : p ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ) ∨ p = 173 ∨ p = 227 :=
    classify ⟨p,by omega⟩ lo hp hl hm
  rcases h with hr | rfl | rfl
  · exact Or.inl hr
  · exact Or.inr (Or.inl ⟨5, 2, by norm_num⟩)
  · exact Or.inr (Or.inl ⟨299/49, -16/49, by norm_num⟩)
