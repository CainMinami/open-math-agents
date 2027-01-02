import OMAReductions.R_oeis_a300286_R1_H1_R1
import Mathlib

/-! Strict suffix minima of a sequence of distinct natural numbers are unbounded. -/

open OMA.S_oeis_a300286 Function Finset

theorem escape300 : ∀ f : ℕ → ℕ, (∀ i j, i < j → f i ≠ f j) →
    ∀ B : ℕ, ∃ i, B ≤ f i ∧ ∀ j, 0 < j → f i < f (i+j) := by
  intro f hf B
  have high (b : ℕ) : ∃ J : ℕ, ∀ j, J ≤ j → b ≤ f j := by
    induction b with
    | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨J,hJ⟩ := ih
      by_cases h : ∃ i, f i = b
      · obtain ⟨i,hi⟩ := h
        refine ⟨J+i+1,fun j hj => ?_⟩
        have he := hf i j (by omega)
        have := hJ j (by omega)
        omega
      · exact ⟨J, fun j hj => lt_of_le_of_ne (hJ j hj) (fun he => h ⟨j,he.symm⟩)⟩
  obtain ⟨J,hJ⟩ := high B
  let S := {v : ℕ | ∃ j, J ≤ j ∧ f j = v}
  have hS : S.Nonempty := ⟨_,J,le_rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.sInf_mem hS
  refine ⟨i,hJ i hi,fun j hj => lt_of_le_of_ne ?_ (hf _ _ (by omega))⟩
  rw [he]
  exact Nat.sInf_le (show f (i+j) ∈ S from ⟨i+j,by omega,rfl⟩)

theorem OMA.solution : OMA.R_oeis_a300286_R1_H1_R1.H3 := escape300
