import OMAReductions.R_EulerBrick_cuboidThree_R2

/- The third Cuboid polynomial is symmetric in its first two parameters: every coefficient is a
symmetric polynomial in `a` and `b`, so exchanging them gives the same polynomial. -/

open Polynomial

theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R2.H1 := by
  intro a b c h
  unfold EulerBrick.CuboidThreeFor at h ⊢
  convert h using 1
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring
