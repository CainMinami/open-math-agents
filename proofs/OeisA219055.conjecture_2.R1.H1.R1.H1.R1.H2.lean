import OMAReductions.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1
import Mathlib

/-! Excluding the four exceptional sets. -/

open Finset

private theorem escapeD (n a b : ℕ) (S B : Finset ℕ)
    (hb : ∀ q ∈ S, q ≤ n) (hsize : 4*B.card < S.card) :
    ∃ q ∈ S, q ∉ B ∧ q+b ∉ B ∧ n-q ∉ B ∧ n-q+a ∉ B := by
  let U := B ∪ B.image (fun v => v-b)
  let V := B.image (fun v => n-v) ∪ B.image (fun v => n+a-v)
  have hU : U.card ≤ 2*B.card := by
    unfold U
    exact (card_union_le _ _).trans (by have h := card_image_le (s := B) (f := fun v => v-b); omega)
  have hV : V.card ≤ 2*B.card := by
    unfold V
    apply (card_union_le _ _).trans
    have h1 := card_image_le (s := B) (f := fun v => n-v)
    have h2 := card_image_le (s := B) (f := fun v => n+a-v)
    omega
  have e : ¬ S ⊆ U ∪ V := by
    intro h
    have := (card_le_card h).trans (card_union_le U V)
    omega
  have ne : ∃ q ∈ S, q ∉ U ∪ V := by
    by_contra! he
    exact e he
  obtain ⟨q,hs,hq⟩ := ne
  simp only [U,V,mem_union,mem_image] at hq
  exact ⟨q, hs, fun h => hq (.inl (.inl h)), fun h => hq (.inl (.inr ⟨q+b,h,by omega⟩)),
    fun h => hq (.inr (.inl ⟨n-q,h,by have := hb q hs; omega⟩)),
    fun h => hq (.inr (.inr ⟨n-q+a,h,by have := hb q hs; omega⟩))⟩

theorem OMA.solution : OMA.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1.H2 := escapeD
