import OMAReductions.R_oeis_a141822_R1_H2_R1
import Mathlib

private theorem short_point {n : ℕ} (z : ZMod n) (t s : ℕ) (le : t ≤ s)
    (bound : 6*t*s ≤ n) (eq : (t : ZMod n)*z = s ∨ (t : ZMod n)*z = -s) :
    6*t*t ≤ n ∧ 6*t*min ((t : ZMod n)*z).val (-((t : ZMod n)*z)).val ≤ n := by
  refine ⟨(Nat.mul_le_mul_left _ le).trans bound,?_⟩
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  have h : (s : ZMod n).val ≤ s := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  rcases eq with hp | hm
  · rw [hp]
    exact (min_le_left _ _).trans h
  · rw [hm,neg_neg]
    exact (min_le_right _ _).trans h

theorem OMA.solution : OMA.R_oeis_a141822_R1_H2_R1.H3 := by
  rintro n x y hxy ⟨t,s,pt,ps,bound,eq⟩
  rcases le_total t s with le | le
  · exact ⟨x,t,Or.inl rfl,pt,short_point x t s le bound eq⟩
  · rw [mul_right_comm] at bound
    refine ⟨y,s,Or.inr rfl,ps,short_point y s t le bound ?_⟩
    have h : (t : ZMod n)*x*y = t := by rw [mul_assoc,hxy,mul_one]
    rcases eq with hp | hm
    · rw [hp] at h
      exact Or.inl h
    · rw [hm,neg_mul] at h
      exact Or.inr (by simpa using congrArg Neg.neg h)
