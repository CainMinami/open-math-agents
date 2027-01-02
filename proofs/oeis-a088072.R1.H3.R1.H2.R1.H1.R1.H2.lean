import OMAReductions.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1.H2 := by
  rintro b ⟨k,hk⟩
  let r : Zsqrtd 2 := Zsqrtd.sqrtd
  have hr : r*r = 2 := by simp [r]
  let t : Zsqrtd 2 := (k : Zsqrtd 2) * (k+1)
  refine ⟨r*t - ((b : Zsqrtd 2)-r), -(r*t), ?_⟩
  change (r*t - ((b : Zsqrtd 2)-r)) * (b+r) + -(r*t)*(b-r) = 1
  rw [hk]
  push_cast
  unfold t
  linear_combination (2*(k:Zsqrtd 2)*((k:Zsqrtd 2)+1)+1)*hr
