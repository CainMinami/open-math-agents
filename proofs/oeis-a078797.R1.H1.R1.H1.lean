import OMAReductions.R_oeis_a078797_R1_H1_R1
import Mathlib

open OMA.S_oeis_a078797

theorem OMA.solution : OMA.R_oeis_a078797_R1_H1_R1.H1 := by
  intro n
  let D : Point → ℕ := fun p => p.1.natAbs^2 + p.2.natAbs^2
  let r := (n : ℝ)^(3/2 : ℝ)
  have h (L : List Point) : (L.map fun p => (D p : ℝ) / r).sum =
      ((L.map D).sum : ℝ) / r := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih,add_div]
  change ((endpoints n).map fun p => (D p : ℝ) / r).sum /
    (((endpoints n).map fun p => (D p : ℝ) / r).length : ℝ) =
    (((endpoints n).map D).sum : ℝ) / ((endpoints n).length * r)
  rw [h,List.length_map,div_div, mul_comm r]
