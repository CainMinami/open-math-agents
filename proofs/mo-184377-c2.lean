import OMAStatements.S_mo_184377_c2

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_184377_c2
open scoped Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184377_c2.main) := by
  intro h
  let W : Mat 2 := !![1, -1; -1, 1]
  let H : ℕ → ℝ → Mat 2 := fun _ x => Matrix.of fun _ _ => x
  let P : ℕ → ℝ → Mat 2 := fun k _ => (k : ℝ) • W
  have hp (k : ℕ) (x : ℝ) : H k x * P k x = 0 := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, H, P, W]
  have ph (k : ℕ) (x : ℝ) : P k x * (H k x)ᵀ = 0 := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, H, P, W]
  obtain ⟨M, C, hm, _, _⟩ := h 2 ℝ (gaussianReal 0 1) 1 1 W H P
    (by
      intro k i j
      change HasLaw (id : ℝ → ℝ) _ _
      exact ⟨measurable_id.aemeasurable, Measure.map_id⟩)
    (by intro x; simp [P])
    (by intro k x; simp [hp])
    (by
      intro k x
      rw [ph]
      simp [P, add_smul])
    (by intro k i j; exact integrable_const _)
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop (𝓝 (M 0 0)) := by
    simpa [P, W] using hm 0 0
  exact not_tendsto_atTop_of_tendsto_nhds ht tendsto_natCast_atTop_atTop
