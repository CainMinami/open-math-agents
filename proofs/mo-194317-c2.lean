import OMAStatements.S_mo_194317_c2

open Real AddCircle OMA.S_mo_194317_c2

private theorem mode (k : ℤ) :
    LaplaceEquation (fourier k) ((k : ℝ) ^ 2) := by
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => fourier k (y : RoundCircle))
      (Complex.I * k * fourier k (x : RoundCircle)) x := by
    convert hasDerivAt_fourier (2 * π) k x using 1
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  refine ⟨fun x => Complex.I * k * fourier k (x : RoundCircle), fun x => ⟨d x, ?_⟩⟩
  have h (z : ℂ) : -(((k : ℝ) ^ 2 : ℝ) : ℂ) * z =
      Complex.I * k * (Complex.I * k * z) := by
    push_cast
    linear_combination -(k : ℂ)^2 * z * Complex.I_sq
  rw [h]
  exact (d x).const_mul (Complex.I * k)

theorem OMA.solution : type_of% @OMA.S_mo_194317_c2.main := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine ⟨?_, fourier, fun k => (k : ℝ) ^ 2, fourierBasis,
    fun s => 2 * riemannZeta (2 * s), fun s => 2 * completedRiemannZeta (2 * s),
    ?_, mode, fun _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x y
    exact ⟨IsometryEquiv.addLeft (y - x), by simp⟩
  · intro k
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 k
  · intro s hs
    dsimp only
    have h : 1 < (2 * s).re := by simp; linarith
    have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 * s)) := by
      simpa using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr h)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h, two_mul (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (2 * s))]
    convert hsum.hasSum.add hsum.hasSum using 1
    funext n
    push_cast
    simp only [neg_sq]
    have e := Complex.natCast_cpow_natCast_mul (n + 1) 2 s
    push_cast at e
    simp only [e]
  · intro s hs
    dsimp only
    have := Complex.Gammaℝ_ne_zero_of_re_pos (s := 2 * s) (by simp; linarith)
    rw [riemannZeta_def_of_ne_zero (by rintro h; simp_all; linarith)]
    field
  · intro s
    simp [← completedRiemannZeta_one_sub (2 * s), mul_sub]
