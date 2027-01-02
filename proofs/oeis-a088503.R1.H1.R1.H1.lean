import OMAReductions.R_oeis_a088503_R1_H1_R1
import Mathlib

/-! The Chinese remainder map preserves the quadratic equation in both directions. -/
open Finset OMA.R_oeis_a088503_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a088503_R1_H1_R1.H1 := by
  intro a b ha hb hc
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let e := ZMod.chineseRemainder hc
  rw [root_card,root_card,root_card, ← card_product]
  have he (z : ZMod (a*b)) : z^2+z+1 = 0 ↔
      ((e z).1^2+(e z).1+1 = 0 ∧ (e z).2^2+(e z).2+1 = 0) := by
    rw [← e.injective.eq_iff, map_add,map_add,map_pow,map_one,map_zero,Prod.ext_iff]
    rfl
  apply card_bij' (fun z _ => e z) (fun w _ => e.symm w)
  · intro z hz
    obtain ⟨h,h'⟩ := (he z).mp (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _, (he _).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨(mem_filter.mp (mem_product.mp hw).1).2,(mem_filter.mp (mem_product.mp hw).2).2⟩
  · intro z _
    exact e.symm_apply_apply z
  · intro w _
    exact e.apply_symm_apply w
