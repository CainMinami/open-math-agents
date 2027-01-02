import OMAStatements.S_mo_13364_c2
import Mathlib

open Finset OMA.S_mo_13364_c2

namespace W2_13364

theorem mem_part {X L : Type} [Fintype X] [DecidableEq L] (f : X → L) (a : L) (x : X) :
    x ∈ part f a ↔ f x = a := by simp [part]

theorem three_le {X : Type} [DecidableEq X] (A B C : Finset X) (hA : A.card = 2) (hB : B.card = 2)
    (hAB : A ≠ B) : 3 ≤ (A ∪ B ∪ C).card := by
  have h1 : (A ∩ B).card ≤ 1 := by
    by_contra h
    have h2 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h3 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hAB (h2.symm.trans h3)
  have := card_union_add_card_inter A B
  have := card_le_card (subset_union_left (s₁ := A ∪ B) (s₂ := C))
  omega

theorem two_of {X : Type} [DecidableEq X] (A B C : Finset X) (hA : A.card = 2) (hB : B.card = 2)
    (hC : C.card = 2) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (h3 : (A ∪ B ∪ C).card = 3)
    (y : X) (hy : y ∈ A ∪ B ∪ C) : (y ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ y ∈ C) ∨ (y ∈ B ∧ y ∈ C) := by
  set U := A ∪ B ∪ C
  have hU : (U.erase y).card = 2 := by rw [card_erase_of_mem hy, h3]
  have key : ∀ D E : Finset X, D ⊆ U → E ⊆ U → D.card = 2 → E.card = 2 → y ∉ D → y ∉ E → D = E := by
    intro D E hD hE hDc hEc hyD hyE
    have sD : D ⊆ U.erase y := fun z hz => mem_erase.2 ⟨fun h => hyD (h ▸ hz), hD hz⟩
    have sE : E ⊆ U.erase y := fun z hz => mem_erase.2 ⟨fun h => hyE (h ▸ hz), hE hz⟩
    exact (eq_of_subset_of_card_le sD (by omega)).trans (eq_of_subset_of_card_le sE (by omega)).symm
  have sA : A ⊆ U := fun z hz => by simp [U, hz]
  have sB : B ⊆ U := fun z hz => by simp [U, hz]
  have sC : C ⊆ U := fun z hz => by simp [U, hz]
  by_contra hn
  simp only [not_or, not_and_or] at hn
  by_cases yA : y ∈ A <;> by_cases yB : y ∈ B <;> by_cases yC : y ∈ C <;> simp_all
  · exact hBC (key B C sB sC hB hC yB yC)
  · exact hAC (key A C sA sC hA hC yA yC)
  · exact hAB (key A B sA sB hA hB yA yB)
  · simp [U] at hy; tauto

end W2_13364

theorem OMA.solution : type_of% @OMA.S_mo_13364_c2.main := by
  refine ⟨?_, ?_⟩
  · intro X L _ _ _ _ _ P Q R hP hQ hR hPQ hPR hQR π σ
    by_contra hlt
    push Not at hlt
    have hge : ∀ a ∈ (univ : Finset L), 3 ≤ (part P a ∪ part Q (π a) ∪ part R (σ a)).card :=
      fun a _ => W2_13364.three_le _ _ _ (hP a) (hQ (π a)) (hPQ _ _)
    have hsum : ∑ a : L, 3 = 3 * Fintype.card L := by simp [mul_comm]
    have heq : ∀ a, (part P a ∪ part Q (π a) ∪ part R (σ a)).card = 3 := by
      have hle : ∑ a : L, (part P a ∪ part Q (π a) ∪ part R (σ a)).card ≤ ∑ a : L, 3 := by
        unfold cost at hlt; omega
      have := (Finset.sum_eq_sum_iff_of_le hge).1 (le_antisymm (Finset.sum_le_sum hge) hle)
      exact fun a => (this a (mem_univ a)).symm
    have h2 := fun a => W2_13364.two_of _ _ _ (hP a) (hQ (π a)) (hR (σ a)) (hPQ _ _) (hPR _ _)
      (hQR _ _) (heq a)
    have hx : ∀ y, Q y = π (P y) ∧ R y = σ (P y) := by
      intro y
      have e1 := h2 (P y) y (by simp [W2_13364.mem_part])
      have e2 := h2 (π.symm (Q y)) y (by simp [W2_13364.mem_part])
      have e3 := h2 (σ.symm (R y)) y (by simp [W2_13364.mem_part])
      obtain ⟨j, hj⟩ : ∃ j, Q y = π j := ⟨π.symm (Q y), by simp⟩
      obtain ⟨k, hk⟩ : ∃ k, R y = σ k := ⟨σ.symm (R y), by simp⟩
      simp only [W2_13364.mem_part, hj, hk, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
        and_true, true_and] at e1 e2 e3 ⊢
      grind
    obtain ⟨a⟩ := (inferInstance : Nonempty L)
    apply hPQ a (π a)
    ext y
    simp only [W2_13364.mem_part, (hx y).1]
    exact ⟨fun h => h ▸ rfl, fun h => π.injective h⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      Equiv.refl _, Equiv.refl _, by decide⟩
