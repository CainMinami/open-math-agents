import OMAStatements.S_mo_56914_c2

theorem OMA.solution : type_of% @OMA.S_mo_56914_c2.main := by
  intro x y z hx hy hz h₁ h₂ h₃
  let a := z / x
  let b := z / y
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have scale (p q r : ℝ) (h : 1 / p < 1 / q + 1 / r) :
      z / p < z / q + z / r := by
    simpa only [mul_add, ← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left h hz
  have hA : a < b + 1 := by simpa [a, b, hz.ne'] using scale x y z h₁
  have hB : b < a + 1 := by simpa [a, b, hz.ne'] using scale y x z h₂
  have hC : 1 < a + b := by simpa [a, b, hz.ne'] using scale z x y h₃
  -- First construct a triangle on a unit base.
  let d := (b^2 + 1 - a^2) / 2
  have hl : 0 < b + d := by
    unfold d
    nlinarith [mul_pos (sub_pos.mpr hA) (show 0 < b + 1 + a by positivity)]
  have hr : 0 < b - d := by
    unfold d
    nlinarith [mul_pos (show 0 < a + 1 - b by linarith) (show 0 < a + b - 1 by linarith)]
  have hp : 0 < b^2 - d^2 := by nlinarith [mul_pos hl hr]
  let h := Real.sqrt (b^2 - d^2)
  have hh : 0 < h := Real.sqrt_pos.2 hp
  have hs : h^2 = b^2 - d^2 := Real.sq_sqrt hp.le
  -- Dilate to make the altitude over the base equal to z.
  let t := z / h
  have ht : 0 < t := div_pos hz hh
  have he : t * h = z := div_mul_cancel₀ _ hh.ne'
  have side (v r : ℝ) (hr' : 0 < r) (e : v^2 + h^2 = (z / r)^2) :
      t * z / Real.sqrt ((t * v)^2 + z^2) = r := by
    have eq : (t * v)^2 + z^2 = (t * (z / r))^2 := by
      calc
        _ = t^2 * (v^2 + h^2) := by rw [← he]; ring
        _ = _ := by rw [e, mul_pow]
    rw [eq, Real.sqrt_sq (by positivity)]
    field_simp
  refine ⟨t, t * d, ht, mul_pos ht hz, ?_, ?_, by field_simp⟩
  · rw [show t * d - t = t * (d - 1) by ring]
    apply side _ _ hx
    change (d - 1)^2 + h^2 = a^2
    rw [hs]
    unfold d
    ring
  · apply side _ _ hy
    change d^2 + h^2 = b^2
    rw [hs]
    ring
