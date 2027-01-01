import OMAReductions.R_Irrational_irrational_e_plus_pi_R2

-- Step Irrational.irrational_e_plus_pi.R2.H1
-- Reduction by @indexasuna. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- If e + π were a rational q, the nonzero polynomial X₀ + X₁ - q would vanish at (e, π),
-- contradicting algebraic independence.
theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R2.H1 := by
  intro h
  rintro ⟨q, hq⟩
  have h0 : (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C q : MvPolynomial (Fin 2) ℚ) = 0 := by
    apply h.eq_zero_of_aeval_eq_zero
    simp [hq]
  have e1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h0
  have e2 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) h0
  simp at e1 e2
  rw [e1] at e2
  norm_num at e2
