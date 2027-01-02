import OMAReductions.R_oeis_a281789_R1_H4_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a281789_R1_H4_R1_H3_R1.H2 := by
  intro v s hd hr
  let t : ℤ := ↑(s / 6)
  have hs : (s : ℤ) = 1 + 6*t := by unfold t; omega
  let h := t - 50*(v : ℤ)^2
  let x := 300*(v : ℤ)^2
  have shift : (s : ℤ) = x + 1 + 6*h := by
    rw [hs]
    unfold x h
    ring
  refine ⟨h, shift, ?_⟩
  have cop : IsCoprime (s : ℤ) 6 := ⟨1, -t, by rw [hs]; ring⟩
  apply (cop.pow_right (n := 3)).dvd_of_dvd_mul_left
  have orig : (s : ℤ) ∣ x^3 + 1 := by unfold x; exact_mod_cast hd
  have ident :
      6^3 * (h*(h-5*v)*(h+5*v)) =
        (s : ℤ) * (x^2 - x + 1 - 6*h*(x+1) + 36*h^2) - (x^3+1) := by
    rw [shift]
    unfold x
    ring
  rw [ident]
  exact dvd_sub (dvd_mul_right _ _) orig
