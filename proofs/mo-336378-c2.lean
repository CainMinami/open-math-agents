import OMAStatements.S_mo_336378_c2
import Mathlib.Init

open OMA.S_mo_336378_c2

private theorem monotonePower {x y : Rat} (hx : 0 < x) (h : x ≤ y) (k : Nat) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp only [Rat.pow_zero, Rat.le_refl]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have hy := Rat.le_trans (Rat.le_of_lt hx) h
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt hx))
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg hy))

theorem OMA.solution : type_of% @OMA.S_mo_336378_c2.main := by
  intro X Y Z dY dZ f g C q hc _ hint hcomplete hweak u
  obtain ⟨s, hs, h⟩ := hweak u
  refine ⟨s, hs, hcomplete _ ?_⟩
  intro ε hε
  have hη : 0 < ε ^ q / C := by
    rw [Rat.lt_div_iff' hc, Rat.mul_zero]
    exact Rat.pow_pos hε
  obtain ⟨N, hN⟩ := h (ε ^ q / C) hη
  refine ⟨N, ?_⟩
  intro i j hi hj
  have hsmall := (Rat.lt_div_iff' hc).mp (hN i j hi hj)
  apply Rat.not_le.mp
  intro hlarge
  have hp := monotonePower hε hlarge q
  have hbound := Rat.le_trans hp (hint (u (s i)) (u (s j)))
  exact (Rat.not_le.mpr hsmall) hbound
