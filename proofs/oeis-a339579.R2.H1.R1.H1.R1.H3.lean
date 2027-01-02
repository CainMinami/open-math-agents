import OMAReductions.R_oeis_a339579_R2_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_oeis_a339579_R2_H1_R1_H1_R1.H3 := by
  intro n L k b hn len row
  let S := (Icc 4 (n*2^b)).filter fun m =>
      ∀ i < k, m*2^i-1 < (m*2^i-1).minFac^3
  have count : (range (b+1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun r => n*2^r)
    · intro r hr
      have rb : r ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have lo : 4 ≤ n*2^r := hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hi := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 2) rb)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,?_⟩
      intro i h
      simpa only [pow_add,← mul_assoc] using row (r+i) (by omega)
    · intro r _ s _ h
      exact Nat.pow_right_injective (by decide : 2 ≤ 2)
        (Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) h)
  rw [card_range] at count
  exact count
