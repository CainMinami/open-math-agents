import OMAReductions.R_oeis_a001438_R2
import Mathlib

/-!
For the small even configurations of #429187 by @kumagi, the five
lines at a cell contribute disjoint sets of other cells. Each costs
at least one further cell. At size six they cover the other five
exactly. At sizes ten and fourteen the sum of the excess occupancies
above two at any cell is at most four and eight respectively.

Source: https://oeis.org/A001438 (the order-ten conjecture).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a001438_R2_H1_R1

open Finset

/-- At size six every pair of distinct chosen cells must share a line. -/
def H1 : Prop :=
  ∀ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
    (∀ i x, (F i x).card = 10) →
    (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) →
    (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) →
    (∀ i (U : Finset (Fin 10 × Fin 10)), ∑ x, (U ∩ F i x).card = U.card) →
    ∀ S : Finset (Fin 10 × Fin 10), (S.card = 6) →
    (∀ i x, (S ∩ F i x).card % 2 = 0) →
    (∀ p ∈ S, ∀ q ∈ S, q ≠ p → ∃ i x, p ∈ F i x ∧ q ∈ F i x) → False

/-- The two larger cases with a local bound at every chosen cell. -/
def H2 : Prop :=
  ∀ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
    (∀ i x, (F i x).card = 10) →
    (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) →
    (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) →
    (∀ i (U : Finset (Fin 10 × Fin 10)), ∑ x, (U ∩ F i x).card = U.card) →
    ∀ S : Finset (Fin 10 × Fin 10), (S.card = 10 ∨ S.card = 14) →
    (∀ i x, (S ∩ F i x).card % 2 = 0) →
    (∀ T ⊂ S, T.Nonempty → ¬ (∀ i x, (T ∩ F i x).card % 2 = 0)) →
    (∀ i x y, x ≠ y → (S ∩ F i x).card + (S ∩ F i y).card ≤ 10) →
    (∀ T : Finset (Fin 10 × Fin 10), T.card % 4 = 2 →
      (∀ i x, (T ∩ F i x).card % 2 = 0) → S.card ≤ T.card) →
    (∀ p ∈ S, ∃ y : Fin 5 → Fin 10, (∀ i, p ∈ F i (y i)) ∧
      (∑ i, ((S ∩ F i (y i)).card - 2)) ≤ S.card - 6) → False

theorem main : H1 → H2 → OMA.R_oeis_a001438_R2.H1 := by
  intro small large F sz dis unique parts S sizes even minimal cap least
  have count : ∀ p ∈ S, ∃ y : Fin 5 → Fin 10, (∀ i, p ∈ F i (y i)) ∧
      (∑ i, ((S ∩ F i (y i)).card - 2)) + 5 =
        (univ.biUnion fun i => (S ∩ F i (y i)).erase p).card ∧
      (univ.biUnion fun i => (S ∩ F i (y i)).erase p) ⊆ S.erase p := by
    intro p hp
    have findLine : ∀ i, ∃ x, p ∈ F i x := by
      intro i
      by_contra! h
      have empty : ∀ x, ({p} : Finset _) ∩ F i x = ∅ := by
        intro x
        ext t
        simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl, ht⟩
        exact h x ht
      have he := parts i {p}
      simp [empty] at he
    choose y hy using findLine
    let B := fun i => (S ∩ F i (y i)).erase p
    have hd : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint B := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro t hi hj
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      obtain ⟨_,hj'⟩ := mem_erase.mp hj
      have hp' : p ∈ F i (y i) ∩ F j (y j) := mem_inter.mpr ⟨hy i, hy j⟩
      have ht' : t ∈ F i (y i) ∩ F j (y j) :=
        mem_inter.mpr ⟨(mem_inter.mp hi').2, (mem_inter.mp hj').2⟩
      obtain ⟨c,hc⟩ := card_eq_one.mp (unique i j hij (y i) (y j))
      rw [hc, mem_singleton] at hp' ht'
      exact hne (ht'.trans hp'.symm)
    refine ⟨y,hy,?_,?_⟩
    · change _ = (univ.biUnion B).card
      rw [card_biUnion hd]
      have he : ∀ i, (B i).card = (S ∩ F i (y i)).card - 2 + 1 := by
        intro i
        have h : p ∈ S ∩ F i (y i) := mem_inter.mpr ⟨hp, hy i⟩
        have hpos := card_pos.mpr (show (S ∩ F i (y i)).Nonempty from ⟨p,h⟩)
        have heven := even i (y i)
        dsimp only [B]
        rw [card_erase_of_mem h]
        omega
      simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    · intro t ht
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨hne,(mem_inter.mp hi').1⟩
  rcases sizes with six | big
  · apply small F sz dis unique parts S six even
    intro p hp q hq hne
    obtain ⟨y,hy,he,hs⟩ := count p hp
    have eq := eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hp]; omega)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (eq.symm ▸ (mem_erase.mpr ⟨hne,hq⟩ : q ∈ S.erase p) :
      q ∈ univ.biUnion fun i => (S ∩ F i (y i)).erase p)
    exact ⟨i,y i,hy i,(mem_inter.mp (mem_erase.mp hi).2).2⟩
  · apply large F sz dis unique parts S big even minimal cap least
    intro p hp
    obtain ⟨y,hy,he,hs⟩ := count p hp
    refine ⟨y,hy,?_⟩
    have h := card_le_card hs
    rw [card_erase_of_mem hp] at h
    omega

end OMA.R_oeis_a001438_R2_H1_R1
