import OMAStatements.S_mo_294723_c2
import Mathlib

namespace MO294723C2

open OMA.S_mo_294723_c2

lemma mono {F : Type} {R : Set (List F × F)} {Δ Γ : Set F} (hsub : Δ ⊆ Γ) {φ : F}
    (h : Deriv R Δ φ) : Deriv R Γ φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp (hsub hφ)
  | rule hr _ ih => exact Deriv.rule hr ih

lemma collect {F : Type} {R : Set (List F × F)} {Γ : Set F} :
    ∀ ps : List F, (∀ ψ ∈ ps, ∃ Δ : Finset F, (↑Δ : Set F) ⊆ Γ ∧ Deriv R (↑Δ : Set F) ψ) →
      ∃ Δ : Finset F, (↑Δ : Set F) ⊆ Γ ∧ ∀ ψ ∈ ps, Deriv R (↑Δ : Set F) ψ
  | [], _ => ⟨∅, by simp, by simp⟩
  | ψ :: ps, h => by
    classical
    obtain ⟨Δ₁, h₁, d₁⟩ := h ψ List.mem_cons_self
    obtain ⟨Δ₂, h₂, d₂⟩ := collect ps (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))
    refine ⟨Δ₁ ∪ Δ₂, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset h₁ h₂
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact mono (by rw [Finset.coe_union]; exact Set.subset_union_left) d₁
      · exact mono (by rw [Finset.coe_union]; exact Set.subset_union_right) (d₂ χ hχ)

lemma compact {F : Type} {R : Set (List F × F)} {Γ : Set F} {φ : F} (h : Deriv R Γ φ) :
    ∃ Δ : Finset F, (↑Δ : Set F) ⊆ Γ ∧ Deriv R (↑Δ : Set F) φ := by
  classical
  induction h with
  | @hyp φ hφ =>
    exact ⟨{φ}, by simpa using hφ, Deriv.hyp (by simp)⟩
  | @rule ps φ hr _ ih =>
    obtain ⟨Δ, hΔ, hd⟩ := collect ps ih
    exact ⟨Δ, hΔ, Deriv.rule hr hd⟩

end MO294723C2

theorem OMA.solution : type_of% @OMA.S_mo_294723_c2.main := by
  intro F R Γ φ
  constructor
  · exact MO294723C2.compact
  · rintro ⟨Δ, hΔ, hd⟩
    exact MO294723C2.mono hΔ hd
