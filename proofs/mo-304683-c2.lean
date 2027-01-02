import OMAStatements.S_mo_304683_c2

open Filter Topology OMA.S_mo_304683_c2
open scoped ContDiff Manifold

private theorem collision (φ : C(Circle, ℝ)) : ∃ z : Circle, φ z = φ (-z) := by
  let d : Circle → ℝ := fun z => φ z - φ (-z)
  have hd : Continuous d := by unfold d; fun_prop
  have hop : d (-1) = -d 1 := by simp [d]
  have hz : (0 : ℝ) ∈ Set.range d := by
    rcases le_total (d 1) 0 with h | h
    · exact intermediate_value_univ 1 (-1) hd ⟨h, by rw [hop]; exact neg_nonneg.mpr h⟩
    · exact intermediate_value_univ (-1) 1 hd ⟨by rw [hop]; exact neg_nonpos.mpr h, h⟩
  obtain ⟨z, he⟩ := hz
  exact ⟨z, sub_eq_zero.mp he⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304683_c2.main) := by
  intro h
  have hr := h 1 (EuclideanSpace ℝ (Fin 1)) (by simp) Circle id contMDiff_id
  have hd : Dense {φ : C(Circle, ℝ) | justified 1 id φ} := dense_of_mem_residual hr
  obtain ⟨φ, hφ⟩ := hd.nonempty
  change justified 1 id φ at hφ
  obtain ⟨z, hz⟩ := collision φ
  have he : z = -z := hφ.1.injective (by
    funext i
    simpa only [delay, Function.iterate_id, id_eq] using hz)
  have hc := congrArg (fun w : Circle => (w : ℂ)) he
  change (z : ℂ) = ((-z : Circle) : ℂ) at hc
  rw [Circle.coe_neg] at hc
  exact Circle.coe_ne_zero z (by linear_combination hc / 2)
