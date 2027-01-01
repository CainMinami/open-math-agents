import OMAStatements.S_mo_301974_c2

open OMA.S_mo_301974_c2
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301974_c2.main) := by
  intro claim
  let unitForm : Form .zero := ⟨fun _ => 1, contDiff_const⟩
  let h : Metric := ⟨unitForm, fun _ => one_pos⟩
  let s : CircleM → ℝ := Real.sin_periodic.lift
  let rho : Form .zero :=
    ⟨fun p => Real.exp (s p), by
      change ContDiff ℝ ∞ (fun x : ℝ => Real.exp (Real.sin x))
      exact Real.contDiff_sin.exp⟩
  let g : Metric := ⟨rho, fun p => Real.exp_pos (s p)⟩
  have harmonic : Harmonic g unitForm := by
    refine ⟨?_, trivial⟩
    change ∀ x : ℝ, deriv (fun _ : ℝ => (1 : ℝ)) x = 0
    simp
  have hc := claim g h .zero unitForm harmonic
  change ∀ x : ℝ, deriv (fun t : ℝ => 1 * Real.exp (Real.sin t) / 1) x = 0 at hc
  have hd := (Real.hasDerivAt_sin (0 : ℝ)).exp
  have hz := hc 0
  simp only [one_mul, div_one] at hz
  rw [hd.deriv] at hz
  simp at hz
