import OMAReductions.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1
import Mathlib

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1.H1 := by
  intro N pos a ha t u ht hu
  let v := (u*a)/(N:ℤ) - (t*a)/(N:ℤ)
  change |v| ≤ _ ∧ |a-v| ≤ _
  have np : 0 < (N:ℤ) := by omega
  let r (i : ℕ) := (i*a)%(N:ℤ)
  have bot (i : ℕ) : 0 ≤ r i := Int.emod_nonneg _ np.ne'
  have top (i : ℕ) : r i < (N:ℤ) := Int.emod_lt_of_pos _ np
  have eq : (N:ℤ)*v = ((u:ℤ)-t)*a + r t - r u := by
    unfold v r
    linarith only [Int.emod_add_mul_ediv ((t:ℤ)*a) (N:ℤ),
      Int.emod_add_mul_ediv ((u:ℤ)*a) (N:ℤ)]
  have step (x l : ℤ) (hl : 0 ≤ l) (e f : ℕ)
      (hx : (N:ℤ)*x = l*a + r e - r f) : |x| ≤ l := by
    have lo := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hl
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hl
    rw [abs_le]
    constructor
    · by_contra! bad
      have b := mul_le_mul_of_nonneg_left (show x ≤ -l-1 by omega) np.le
      linarith only [b,hx,lo,bot e,top f]
    · by_contra! bad
      have b := mul_le_mul_of_nonneg_left (show l+1 ≤ x by omega) np.le
      linarith only [b,hx,hi,top e,bot f]
  rw [Nat.cast_sub (show u-t ≤ N by omega),Nat.cast_sub ht.le]
  exact ⟨step _ _ (by omega) t u eq,step _ _ (by omega) u t (by linarith only [eq])⟩
