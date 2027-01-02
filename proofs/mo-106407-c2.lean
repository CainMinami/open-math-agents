import OMAStatements.S_mo_106407_c2

open MeasureTheory OMA.S_mo_106407_c2

theorem OMA.solution : type_of% @OMA.S_mo_106407_c2.main := by
  constructor
  · intro t ht
    refine ⟨t * Complex.I, -(t * Complex.I), ?_, ?_, ?_, ?_⟩
    · simpa using ht
    · simpa using ht
    · intro z
      calc
        _ = z^2 - (t : ℂ)^2 * Complex.I^2 := by rw [Complex.I_sq]; ring
        _ = _ := by ring
    · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  intro n _ a r hr Ω
  have compat : ∀ f : Space n → ℝ, IntegrableOn f Ω volume → HasSolution Ω f →
      (∫ x in Ω, f x) = 0 := by
    rintro f _ ⟨u, g, _, h⟩
    simpa using (h (fun _ => 1) contDiff_const).symm
  refine ⟨compat, ?_⟩
  intro hall
  have hfin : volume Ω < ⊤ := measure_ball_lt_top
  have hone : IntegrableOn (fun _ : Space n => (1 : ℝ)) Ω volume :=
    integrableOn_const hfin.ne
  have hpos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne' hfin.ne
  exact hpos.ne' (by simpa using compat _ hone (hall _ hone))
