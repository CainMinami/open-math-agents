import OMAStatements.S_oeis_a160487_c2

open OMA.S_oeis_a160487_c2

private theorem sp (r : ℕ) : 0 < step r := by unfold step; positivity

private theorem pp (r : ℕ) : 0 < p r := by
  induction r with
  | zero => simp [p]
  | succ r ih =>
    rw [p]
    apply Nat.lcm_pos (Nat.mul_pos ih (sp r))
    unfold b
    have hn := Nat.mul_pos (show 0 < 2*r+2 by omega) (delta r).den_pos
    exact Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)

theorem OMA.solution : type_of% @OMA.S_oeis_a160487_c2.main := by
  intro g r
  induction r with
  | zero => intro k; simp [gl, central, lambda, h, p]
  | succ r ih =>
    have hp : (p r : ℚ) ≠ 0 := by exact_mod_cast (pp r).ne'
    have hq : (p (r+1) : ℚ) ≠ 0 := by exact_mod_cast (pp (r+1)).ne'
    have hs : (step r : ℚ) ≠ 0 := by exact_mod_cast (sp r).ne'
    have hf : (Nat.factorial (2*r) : ℚ) ≠ 0 := by positivity
    have hh : h (r+1) = (p (r+1) : ℚ) * h r / ((p r : ℚ) * step r) := by
      unfold h
      rw [show 2*(r+1) = 2*r+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      unfold step
      push_cast
      field_simp
      <;> ring
    have hr : h r ≠ 0 := div_ne_zero hp hf
    intro k
    cases k with
    | zero =>
      have hl : lambda r 0 = (p r : ℚ) * first r := by
        cases r <;> simp [lambda, first]
      rw [gl, central, lambda, first, ih, hl, hh]
      field_simp
      <;> ring
    | succ k =>
      rw [gl, central, lambda, zl, ih, ih, hh]
      field_simp
      <;> ring
