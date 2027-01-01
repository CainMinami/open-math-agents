import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H2 := by
  intro X Y P Q d B z C xp yp px qy big side prod L
  have le : L ≤ max X Y := max_le big
    (max_le ((Nat.le_of_dvd xp px).trans (le_max_left _ _))
      ((Nat.le_of_dvd yp qy).trans (le_max_right _ _)))
  rw [← prod]
  apply Nat.mul_le_mul_right
  rcases side with h|h
  · rw [max_eq_left (by omega : Y ≤ X)] at le
    exact Nat.mul_le_mul le (by omega)
  · rw [max_eq_right (by omega : X ≤ Y)] at le
    rw [mul_comm X Y]
    exact Nat.mul_le_mul le (by omega)
