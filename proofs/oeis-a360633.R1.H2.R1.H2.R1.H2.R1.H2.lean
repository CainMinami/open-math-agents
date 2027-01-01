import OMAReductions.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m U V lm su sv cover greedy A B C H bad
  constructor
  · intro q hq
    rcases mem_union.mp hq with vb|p
    · exact (mem_filter.mp vb).1
    obtain ⟨hq,pq⟩ := mem_filter.mp p
    obtain ⟨mq,up⟩ := mem_Ico.mp hq
    have no : q ∉ U := by
      intro qu
      have s : A ⊆ U.filter (· < q) := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le mq⟩
      exact bad.not_ge ((card_le_card s).trans
        (((greedy q pq up).mp qu).trans (card_filter_le _ _)))
    obtain ⟨a,au,b,bv,e⟩ := cover q (mem_Ico.mpr (by omega))
    rcases (Nat.dvd_prime pq).mp (show a ∣ q from ⟨b,e.symm⟩) with h|h
    · rw [h,one_mul] at e
      exact e ▸ bv
    exact False.elim (no (h ▸ au))
  intro x hx
  obtain ⟨h,missing⟩ := mem_filter.mp hx
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_sdiff.mp h).1
  obtain ⟨a,au,b,bv,e⟩ := cover x (mem_Ico.mpr (by omega))
  by_cases ha : a = 1
  · rw [ha,one_mul] at e
    exact mem_union_right _ (e ▸ bv)
  by_cases hb : b = 1
  · rw [hb,mul_one] at e
    exact mem_union_left _ (e ▸ au)
  have aa := (mem_Ico.mp (su au)).1
  have bb := (mem_Ico.mp (sv bv)).1
  have ab := Nat.mul_le_mul_left a (by omega : 2 ≤ b)
  have ba := Nat.mul_le_mul_right b (by omega : 2 ≤ a)
  exact False.elim (missing ⟨a,mem_filter.mpr ⟨au,by omega⟩,
    b,mem_filter.mpr ⟨bv,by omega⟩,e⟩)

