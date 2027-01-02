import OMAStatements.S_arxiv_2309_12248_c2
import Mathlib

/-
Route: inclusion-exclusion for the vertex sets and the edge sets, the Laman counts of `G`, `G₁`, `G₂`,
and the two distinct endpoints of the elimination edge `e`, which lie in both `W₁` and `W₂`.
-/

namespace K2_arxiv_2309_12248

open OMA.S_arxiv_2309_12248_c2

variable {V : Type} [Fintype V] [DecidableEq V]

lemma two_le_inter {W₁ W₂ : Finset V} {E₁ E₂ : Finset (Sym2 V)} {e : Sym2 V}
    (h₁ : IsRigidityCircuit W₁ E₁) (h₂ : IsRigidityCircuit W₂ E₂) (he₁ : e ∈ E₁) (he₂ : e ∈ E₂) :
    2 ≤ (W₁ ∩ W₂).card := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := by
      intro hxy; subst hxy; exact (h₁.1 _ he₁).1 (Sym2.mk_isDiag_iff.mpr rfl)
    have hx : x ∈ W₁ ∩ W₂ :=
      Finset.mem_inter.mpr ⟨(h₁.1 _ he₁).2 x (Sym2.mem_mk_left x y),
        (h₂.1 _ he₂).2 x (Sym2.mem_mk_left x y)⟩
    have hy : y ∈ W₁ ∩ W₂ :=
      Finset.mem_inter.mpr ⟨(h₁.1 _ he₁).2 y (Sym2.mem_mk_right x y),
        (h₂.1 _ he₂).2 y (Sym2.mem_mk_right x y)⟩
    have hsub : ({x, y} : Finset V) ⊆ W₁ ∩ W₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hxy] at this

end K2_arxiv_2309_12248

open OMA.S_arxiv_2309_12248_c2 K2_arxiv_2309_12248 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_12248_c2.main := by
  intro V _ _ W E W₁ E₁ W₂ E₂ e hG h₁ h₂ hCR
  obtain ⟨he₁, he₂, hW, hE⟩ := hCR
  have hk := two_le_inter h₁ h₂ he₁ he₂
  have hV := Finset.card_union_add_card_inter W₁ W₂
  have hEu := Finset.card_union_add_card_inter E₁ E₂
  have hEr : E.card + 1 = (E₁ ∪ E₂).card := by
    rw [hE]
    exact Finset.card_erase_add_one (Finset.mem_union_left _ he₁)
  have cG := hG.2.1
  have c₁ := h₁.2.1
  have c₂ := h₂.2.1
  rw [← hW] at hV
  refine ⟨by omega, by omega, hk, by omega, by omega⟩
