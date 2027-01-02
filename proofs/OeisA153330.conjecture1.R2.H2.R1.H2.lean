import OMAReductions.R_OeisA153330_conjecture1_R2_H2_R1
import Mathlib

/-! Collatz density estimates. -/

open Finset OeisA153330
open scoped Classical

theorem OMA.solution : OMA.R_OeisA153330_conjecture1_R2_H2_R1.H2 := by
  intro P ev odd S G n
  let E := (Icc 1 (n/2)).filter P
  let A := (range (n/4)).filter fun i => P (9*i+8)
  let B := (range (n/16)).filter fun i => P (9*i+8)
  let X := E.image (fun i => 2*i)
  let Y := A.image (fun i => 4*i+3)
  let Z := B.image (fun i => 16*i+13)
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    omega
  have dis' : Disjoint (X ∪ Y) Z := by
    apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨k,_,hk⟩ := mem_image.mp hz
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      omega
    · obtain ⟨j,_,hj⟩ := mem_image.mp h
      omega
  have sub : X ∪ Y ∪ Z ⊆ (Icc 1 n).filter P := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        have := mem_Icc.mp hi
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ev i hp⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        have := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(odd i hp).1⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(odd i hp).2⟩
  have eqX : X.card = E.card := card_image_of_injective _ (by intro i j h; dsimp at h; omega)
  have eqY : Y.card = A.card := card_image_of_injective _ (by intro i j h; dsimp at h; omega)
  have eqZ : Z.card = B.card := card_image_of_injective _ (by intro i j h; dsimp at h; omega)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis,eqX,eqY,eqZ] at h
  exact h
