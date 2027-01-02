import OMAStatements.S_mo_402943_c2

open OMA.S_mo_402943_c2

noncomputable section

private def flow (a : ℝ) : Field := fun z =>
  ![z.2 1 * Real.cos (a * z.1), 0, z.2 1 * Real.sin (a * z.1)]

private theorem smooth (a : ℝ) : ContDiff ℝ ⊤ (flow a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [flow] <;> fun_prop

private theorem solves (μ a : ℝ) : Sol μ (fun x => flow 0 (0, x)) (flow a) := by
  refine ⟨smooth a, fun x => by simp [flow], ?_⟩
  intro z
  have energy : (fun t : ℝ => ∑ i, (flow a (t, z.2) i)^2) =
      fun _ => (z.2 1)^2 := by
    funext t
    simp [flow, Fin.sum_univ_succ, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
  rw [energy]
  simp [Fin.sum_univ_succ, flow, D, Pi.single_apply]

theorem OMA.solution : type_of% @OMA.S_mo_402943_c2.main := by
  intro μ
  refine ⟨fun x => flow 0 (0, x), (smooth 0).comp
    (show ContDiff ℝ ⊤ (fun x : V => ((0 : ℝ), x)) by fun_prop),
    ⟨0, 1, ?_⟩, flow 0, flow 1, solves μ 0, solves μ 1, ?_⟩
  · intro h
    have e := congrFun h 0
    simp [flow] at e
  · intro h
    have e := congrFun (congrFun h (Real.pi, 1)) 0
    simp [flow] at e
    norm_num at e
