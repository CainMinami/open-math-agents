import OMAReductions.R_oeis_a309581_R1_H4_R1
import Mathlib

open OMA.S_oeis_a309581 Filter

theorem OMA.solution : OMA.R_oeis_a309581_R1_H4_R1.H1 := by
  rintro ⟨hclass, hrel⟩
  have hmul := hrel.mul hclass
  have htarget : (2 / 3 : ℝ) * (1 / 4) = 1 / 6 := by norm_num
  rw [htarget] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 17] with x hx
  have hfin : {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1}.Finite :=
    (Set.finite_Iic x).subset fun _ hp => hp.1
  have hne : ({p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : Set ℕ).Nonempty :=
    ⟨17, hx, by norm_num, by decide⟩
  have hpos : 0 < Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} :=
    (Set.ncard_pos hfin).mpr hne
  have hnz : (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  rw [div_mul_div_cancel₀ hnz]
