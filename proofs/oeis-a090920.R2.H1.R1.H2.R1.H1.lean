import OMAReductions.R_oeis_a090920_R2_H1_R1_H2_R1
import Mathlib

/-! Count the permitted powers in every row. -/
open Finset

namespace OMA.P_A090920_count

lemma unweight (n C B : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hn : 1 < n) (hc : 0 < C) (hf : ∀ j ∈ s, C ≤ f j) :
    ∃ b : ℕ → ℕ, (∀ j ∈ s, C * n^(b j) ≤ f j) ∧
      ((s ×ˢ Icc 1 B).filter fun w => C * n^w.2 ≤ f w.1).card = ∑ j ∈ s, b j := by
  refine ⟨fun j => ((Icc 1 B).filter fun i => C*n^i ≤ f j).card,?_,?_⟩
  · intro j hj
    have hv : f j / C ≠ 0 := (Nat.div_pos (hf j hj) hc).ne'
    have hs : ((Icc 1 B).filter fun i => C*n^i ≤ f j) ⊆ Icc 1 (Nat.log n (f j/C)) := by
      intro i hi
      obtain ⟨h,hb⟩ := mem_filter.mp hi
      refine mem_Icc.mpr ⟨(mem_Icc.mp h).1,(Nat.le_log_iff_pow_le hn hv).mpr ?_⟩
      rw [Nat.le_div_iff_mul_le hc,mul_comm]
      exact hb
    have hcard := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
    rw [mul_comm,← Nat.le_div_iff_mul_le hc,← Nat.le_log_iff_pow_le hn hv]
    exact hcard
  · simp only [card_filter,sum_product]

end OMA.P_A090920_count

theorem OMA.solution : OMA.R_oeis_a090920_R2_H1_R1_H2_R1.H1 := OMA.P_A090920_count.unweight

