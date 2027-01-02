import OMAStatements.S_mo_387097_c2

open MeasureTheory OMA.S_mo_387097_c2
open scoped RealInnerProductSpace

private theorem vanish (g : E → E) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : E) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have hi := ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
    (μ := volume) (hc.fderiv_apply ℝ v)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ : E => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_387097_c2.main := by
  intro f hf hs A b hc
  let g := fun x => f x - (A x + b)
  have hg : ContDiff ℝ 1 g := hf.sub (A.contDiff.add contDiff_const)
  have dg (x : E) : fderiv ℝ g x = fderiv ℝ f x - A := by
    exact (((hf.differentiable one_ne_zero x).hasFDerivAt).sub
      (A.hasFDerivAt.add_const b)).fderiv
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp (show IsCompact (tsupport g) from hc).ne_univ
  have dz : fderiv ℝ f z = A := by
    apply sub_eq_zero.mp
    rw [← dg]
    exact fderiv_of_notMem_tsupport ℝ hz
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (x : E) => fderiv ℝ g x (e i)
  have cd (i) : Continuous (D i) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have id' (i) : Integrable (D i) volume :=
    (cd i).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (e i))
  let q := fun x => ∑ i, ‖D i x‖ ^ 2
  let p := fun (i : Fin 3) (x : E) => ⟪A (e i), D i x⟫
  have he : q = fun x => -2 * ∑ i, p i x := by
    funext x
    have h := hs x z 1 le_rfl (by decide)
    rw [dz, pow_one, pow_one] at h
    change (∑ i, ⟪fderiv ℝ f x (e i), fderiv ℝ f x (e i)⟫) =
      ∑ i, ⟪A (e i), A (e i)⟫ at h
    simp only [real_inner_self_eq_norm_sq] at h
    simp only [q, D, p, dg, sub_apply, norm_sub_sq_real,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (A _),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]
    ring
  have ip (i) : Integrable (p i) volume := (id' i).const_inner _
  have iq : Integrable q volume := by
    rw [he]
    exact (integrable_finsetSum _ (fun i _ => ip i)).const_mul _
  have iz : ∫ x, q x = 0 := by
    rw [he, integral_const_mul, integral_finsetSum _ (fun i _ => ip i)]
    have hp (i) : ∫ x, p i x = 0 := by
      unfold p
      rw [integral_inner (id' i)]
      simp [D, vanish g hg hc]
    simp [hp]
  have nn : 0 ≤ q := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have cq : Continuous q := continuous_finsetSum _ fun i _ => (cd i).norm.pow 2
  have zero : q = 0 := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg nn iq).mp iz) cq continuous_const
  have flat (x : E) : fderiv ℝ g x = 0 := by
    have hx : ∑ i, ‖D i x‖ ^ 2 = 0 := congrFun zero x
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖D i x‖)).mp hx
    apply ContinuousLinearMap.coe_injective
    apply e.toBasis.ext
    intro i
    change D i x = 0
    simpa using hv i (Finset.mem_univ i)
  have gz : g z = 0 := image_eq_zero_of_notMem_tsupport hz
  have ge := eq_of_fderiv_eq (hg.differentiable one_ne_zero)
    (differentiable_const (c := (0 : E))) (fun x => by simp [flat]) z gz
  intro x
  exact sub_eq_zero.mp (congrFun ge x)

