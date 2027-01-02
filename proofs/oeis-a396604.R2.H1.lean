import OMAReductions.R_oeis_a396604_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A396604
-- Same walk as our A396836 proof in https://github.com/lefttosolve2/open-math-agents/pull/434787
-- Order cells first by ring and then by a coordinate along the four sides.
-- At a corner the coordinate continues, and at a new ring the radius grows.

open OMA.S_oeis_a396604

theorem OMA.solution : OMA.R_oeis_a396604_R2.H1 := by
  unfold OMA.R_oeis_a396604_R2.H1
  let rank := fun z : ℤ × ℤ =>
    let x := z.1
    let y := z.2
    if 0 < x ∧ -x < y ∧ y < x then (x,-y)
    else if y < 0 ∧ y < x ∧ x ≤ -y then (-y,-2*y-x)
    else if x < 0 ∧ x ≤ y ∧ y < -x then (-x,-4*x+y)
    else (y,6*y+x)
  let lt := fun a b : ℤ × ℤ => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
  have step (i : ℕ) : lt (rank (position i)) (rank (position (i+1))) := by
    rw [position]
    generalize position i = z
    obtain ⟨x,y⟩ := z
    simp only [nextPosition, rank, lt]
    split_ifs <;> simp at * <;> omega
  have grow (i j : ℕ) (h : i < j) : lt (rank (position i)) (rank (position j)) := by
    induction j, h using Nat.le_induction with
    | base => exact step i
    | succ j _ ih =>
      have := step j
      unfold lt at *
      omega
  intro i j h
  rcases lt_trichotomy i j with l | e | l
  · have := grow i j l
    rw [h] at this
    simp [lt] at this
  · exact e
  · have := grow j i l
    rw [h] at this
    simp [lt] at this
