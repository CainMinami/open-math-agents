import OMAReductions.R_oeis_a199307_R2_H1_R1
import Mathlib
open Finset

namespace CubicPeriod

lemma periods (d : ℕ) (m : ℕ) :
    ((Icc 1 (m*d)).filter (fun k => d ∣ 4*k^3+1)).card =
      m * ((Icc 1 d).filter (fun k => d ∣ 4*k^3+1)).card := by
  let a := fun k : ℕ => if d ∣ 4*k^3+1 then (1:ℕ) else 0
  have eq (x : ℕ) : Icc 1 x = Ico 1 (x+1) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [card_filter,card_filter,eq,eq]
  change (∑ i ∈ Ico 1 (m*d+1), a i) = m * (∑ i ∈ Ico 1 (d+1), a i)
  induction m with
  | zero => simp
  | succ m ih =>
    have per (x : ℕ) : a (m*d+x) = a x := by
      have c : x ≡ m*d+x [MOD d] :=
        (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _)
      have e := (((c.pow 3).mul_left 4).add_right 1).dvd_iff (dvd_refl d)
      simp only [a,e]
    have shift := sum_Ico_add a 1 (d+1) (m*d)
    simp_rw [per] at shift
    rw [show 1 + m*d = m*d+1 by omega,show d+1+m*d=(m+1)*d+1 by ring] at shift
    have le : m*d+1 ≤ (m+1)*d+1 := by rw [add_mul]; omega
    rw [← sum_Ico_consecutive a (by omega : 1 ≤ m*d+1) le,ih,← shift,add_mul,one_mul]

end CubicPeriod

theorem OMA.solution : OMA.R_oeis_a199307_R2_H1_R1.H2 := by
  intro N d hd
  let F := fun x : ℕ => ((Icc 1 x).filter (fun k => d ∣ 4*k^3+1)).card
  have mono : Monotone F := by
    intro x y xy
    exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl xy))
  constructor
  · exact (CubicPeriod.periods d (N/d)).symm.le.trans (mono (Nat.div_mul_le_self N d))
  · have l : N ≤ (N/d+1)*d := by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add hd).le
    exact (mono l).trans (CubicPeriod.periods d _).le
