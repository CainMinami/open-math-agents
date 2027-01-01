import OMAStatements.S_mo_277650_c2

open MeasureTheory OMA.S_mo_277650_c2
open scoped unitInterval

private theorem kernel_int (a b : ℂ) :
    (∫ s : I, kernel a b s) = Complex.betaIntegral a b := by
  let f : ℝ → ℂ := fun s => (s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1)
  change (∫ s : Set.Icc (0 : ℝ) 1, f s) = ∫ s in (0 : ℝ)..1, f s
  rw [integral_subtype measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

theorem OMA.solution : type_of% @OMA.S_mo_277650_c2.main := by
  obtain ⟨p, hp, hmap⟩ := ((volume : Measure I).prod (volume : Measure I)).exists_measurable_map_eq
  refine ⟨p, hp, hmap, ?_⟩
  intro x y z hx hy hz
  let F : I × I → ℂ := fun q => kernel x y q.1 * kernel (x + y) z q.2
  have hm : Measurable F := by
    unfold F kernel
    fun_prop
  have hxy : 0 < (x + y).re := add_pos hx hy
  have hn := Complex.Gamma_ne_zero_of_re_pos (s := x + y + z) (add_pos hxy hz)
  change _ = ∫ t, F (p t)
  rw [← integral_map hp.aemeasurable hm.aestronglyMeasurable, hmap]
  unfold F
  rw [integral_prod_mul, kernel_int, kernel_int, div_eq_iff hn,
    Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy]
  calc
    _ = Complex.Gamma (x + y) * Complex.Gamma z * Complex.betaIntegral x y := by ring
    _ = _ := by rw [Complex.Gamma_mul_Gamma_eq_betaIntegral hxy hz]; ring
