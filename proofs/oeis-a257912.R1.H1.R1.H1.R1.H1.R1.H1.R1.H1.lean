import OMAReductions.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a257912 OMA.R_oeis_a257912_R1
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a d N L U r s hcard h hp hr hs
  let A := (Icc 1 N).filter (fun i => L ≤ aSeq a d i ∧ aSeq a d i ≤ U ∧
    aSeq a d i + s ≤ aSeq a d (i+1))
  let B := (Icc 1 (N-1)).filter (fun j => L+r ≤ aSeq a d j ∧ aSeq a d j ≤ U+s)
  by_contra! miss
  have sub : A.image (fun i => aSeq a d i + h) ⊆ B.image (aSeq a d) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hl,hu,hv⟩ := mem_filter.mp hi
    obtain ⟨hi1,hiN⟩ := mem_Icc.mp hi
    have hm := miss (i+1) (by omega) (by omega)
    rw [dSeq_succ a d hi1] at hm
    have big : aSeq a d i + h < aSeq a d (i+1) := by omega
    rcases blocked_of_lt hi1 (by omega) big with ⟨j,hj,hji,he⟩|⟨j,hj,hji,he⟩
    · have lt : j < i := by
        by_contra! hab
        rw [show j=i by omega] at he
        omega
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,by omega⟩,by omega,by omega⟩,he⟩
    · exact (miss j hj (by omega) (by omega)).elim
  have inj : Set.InjOn (fun i => aSeq a d i + h) ↑A := by
    intro i hi j hj he
    exact (aSeq_inj (mem_Icc.mp (mem_filter.mp hi).1).1
      (mem_Icc.mp (mem_filter.mp hj).1).1).mp (Nat.add_right_cancel he)
  exact hcard.not_ge ((card_image_of_injOn inj).symm.le.trans
    ((card_le_card sub).trans card_image_le))

