import OMAStatements.S_mo_487472_c2
import Mathlib

namespace W12Copp487472
open OMA.S_mo_487472_c2

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma sol (d : ZMod p) (c : Fin n → ZMod p) (x0 : ZMod p) (h : ∀ i, x0 + c i ≠ 0) :
    Sys d c x0 (fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
      ∀ x : Fin n → ZMod p, Sys d c x0 x →
        x = fun i => c i + (d - c i ^ 2) / (x0 + c i) := by
  constructor
  · intro i
    have hi := h i
    field_simp
    ring
  · intro x hx
    funext i
    have hi := h i
    have := hx i
    field_simp
    linear_combination this

lemma big (d : ZMod p) (c : Fin n → ZMod p) :
    (p - n : ℕ) ≤ {x0 : ZMod p | ∃ x, Sys d c x0 x}.ncard := by
  classical
  have hsub : (Set.range fun i => -c i)ᶜ ⊆ {x0 : ZMod p | ∃ x, Sys d c x0 x} := by
    intro x0 hx0
    have h : ∀ i, x0 + c i ≠ 0 := by
      intro i hi
      exact hx0 ⟨i, by linear_combination -hi⟩
    exact ⟨_, (sol d c x0 h).1⟩
  have hfin : ({x0 : ZMod p | ∃ x, Sys d c x0 x}).Finite := Set.toFinite _
  have hmono : ((Set.range fun i => -c i)ᶜ).ncard ≤ _ := Set.ncard_le_ncard hsub hfin
  refine le_trans ?_ hmono
  have hr : (Set.range fun i => -c i).ncard ≤ n := by
    have h1 : (Set.range fun i => -c i) = (fun i : Fin n => -c i) '' Set.univ := by
      rw [Set.image_univ]
    rw [h1]
    refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
    simp [Set.ncard_univ]
  have hcard : Nat.card (ZMod p) = p := by
    simp [Nat.card_eq_fintype_card]
  have hcompl := Set.ncard_add_ncard_compl (Set.range fun i => -c i) (Set.toFinite _)
    (Set.toFinite _)
  rw [hcard] at hcompl
  omega

end W12Copp487472

theorem OMA.solution : type_of% @OMA.S_mo_487472_c2.main := by
  intro p _ d n c
  exact ⟨fun x0 h => W12Copp487472.sol d c x0 h, W12Copp487472.big d c⟩
