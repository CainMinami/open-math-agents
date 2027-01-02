import OMAReductions.R_oeis_a307087_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a307087 Filter Finset

theorem OMA.solution : OMA.R_oeis_a307087_R1_H2_R1_H2_R1.H2 := by
  intro f B h
  by_contra! hn
  have h' : ∀ᶠ i : ℕ in atTop, ∀ a ∈ Finset.range (B+1), f i ≠ a := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact hn a (by have := Finset.mem_range.mp ha; omega)
  obtain ⟨i,hi,hb⟩ := (h.and_eventually h').exists
  exact hb (f i) (Finset.mem_range.mpr (by omega)) rfl
