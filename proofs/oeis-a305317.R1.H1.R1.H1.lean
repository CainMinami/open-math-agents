import OMAReductions.R_oeis_a305317_R1_H1_R1

-- Credit: @sashaMSU
/-! Reduction modulo four forces all three variables to be even. Dividing by
four preserves the equation with twice the parameter and halves c. -/

private lemma parity (a b c r : ZMod 4)
    (h : a^2 + b^2 + c^2 = 2 * r * a * b * c) :
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 := by
  revert a b c r
  decide +kernel

private lemma half (a : ℕ) (h : 2 * (a : ZMod 4) = 0) : 2 ∣ a := by
  have ha : 4 ∣ 2 * a := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ha

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1.H1 := by
  intro a b c
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    intro r hc e
    have eq := congrArg (fun x : ℕ => (x : ZMod 4)) e
    push_cast at eq
    obtain ⟨ha,hb,hc'⟩ := parity a b c r eq
    obtain ⟨u,rfl⟩ := half a ha
    obtain ⟨v,rfl⟩ := half b hb
    obtain ⟨w,rfl⟩ := half c hc'
    apply ih w (by omega) u v (2*r) (by omega)
    linarith only [e]
