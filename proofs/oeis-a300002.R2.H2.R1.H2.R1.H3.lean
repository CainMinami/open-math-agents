import OMAReductions.R_oeis_a300002_R2_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H2_R1.H3 := by
  classical
  intro a y M L late secant
  let project := fun t : ℕ × ℕ => t.2 + (t.2-t.1)*(a t.2-y)/(a t.1-a t.2)
  let pairs := ((range L) ×ˢ (range L)).filter fun t =>
    let i := t.1
    let j := t.2
    i < j ∧ y < a j ∧ a j < a i ∧
    (a i-a j) ∣ (j-i)*(a j-y) ∧
    (j-i)*(a j-y) < (a i-a j)*(L-j)
  apply le_trans _ (show (pairs.image project).card ≤ pairs.card from card_image_le)
  apply card_le_card
  intro n hn
  obtain ⟨bound,S,sub,fresh,two,hit⟩ := mem_filter.mp hn
  obtain ⟨_,top⟩ := mem_Ico.mp bound
  obtain ⟨i,j,lt,rfl⟩ : ∃ i j, i < j ∧ S = {i,j} := by
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,rfl⟩
    · exact ⟨j,i,h,pair_comm ..⟩
  have jn : j < n := mem_range.mp (sub (by simp))
  have jm : M ≤ j := by
    by_contra! small
    apply fresh
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    exact mem_range.mpr (by omega)
  have above := late j jm
  obtain ⟨dec,eq⟩ := secant i j n lt jn above hit
  have pos : 0 < a i-a j := by omega
  refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (show i < L by omega),mem_range.mpr (show j < L by omega)⟩,
    lt,above,dec,⟨n-j,eq⟩,?_⟩,?_⟩
  · exact eq.trans_lt (Nat.mul_lt_mul_of_pos_left (show n-j < L-j by omega) pos)
  · change j + (j-i)*(a j-y)/(a i-a j) = n
    rw [eq,Nat.mul_div_cancel_left _ pos]
    omega
