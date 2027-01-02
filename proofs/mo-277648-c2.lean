import OMAStatements.S_mo_277648_c2
import Mathlib.Init

open OMA.S_mo_277648_c2

private theorem cyclic (a b c : V) : det b c a = det a b c := by
  unfold det cross
  dsimp only
  grind

private theorem doubleCross (a b c : V) (s t : Rat) :
    scale t (cross (scale s (cross c a)) (scale s (cross a b))) =
      scale (t * (s * s) * det a b c) a := by
  apply Prod.ext
  · simp only [scale, cross, det]
    grind
  · apply Prod.ext
    · simp only [scale, cross, det]
      grind
    · simp only [scale, cross, det]
      grind

theorem OMA.solution : type_of% @OMA.S_mo_277648_c2.main := by
  intro a b c s t
  have hb := doubleCross b c a s t
  have hc := doubleCross c a b s t
  rw [cyclic a b c] at hb
  rw [cyclic b c a, cyclic a b c] at hc
  exact Prod.ext (doubleCross a b c s t) (Prod.ext hb hc)
