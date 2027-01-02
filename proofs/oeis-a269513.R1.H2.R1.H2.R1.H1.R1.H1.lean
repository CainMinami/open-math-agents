import OMAReductions.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Filter Finset OMA.S_oeis_a269513
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro D T E L hL hp
  let g := fun x i => D i + E i + L * |x - T i|
  let f := fun x => ⨅ i, g x i
  have lower (i : ℕ) (x : ℝ) (j : ℕ) : D i - E i - L * |T i - x| ≤ g x j := by
    have a := (abs_le.mp (hp i j)).2
    have b := mul_le_mul_of_nonneg_left (abs_sub_le (T i) x (T j)) hL
    unfold g
    linarith
  have bdd (x : ℝ) : BddBelow (Set.range (g x)) := by
    refine ⟨D 0 - E 0 - L * |T 0 - x|, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact lower 0 x j
  have lip (x y : ℝ) : f x - L * |x - y| ≤ f y := by
    refine le_ciInf fun i => ?_
    have a : f x ≤ g x i := ciInf_le (bdd x) i
    have b := mul_le_mul_of_nonneg_left (abs_sub_le x y (T i)) hL
    unfold g at a ⊢
    linarith
  refine ⟨f, fun x y => ?_, fun i => ?_⟩
  · have hy := lip y x
    rw [abs_sub_comm y x] at hy
    exact abs_le.mpr ⟨by linarith, by linarith [lip x y]⟩
  · have lo : D i - E i - L * |T i - T i| ≤ f (T i) := le_ciInf (lower i (T i))
    have hi : f (T i) ≤ g (T i) i := ciInf_le (bdd _) i
    simp only [g, sub_self, abs_zero, mul_zero, sub_zero, add_zero] at lo hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
