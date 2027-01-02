import OMAStatements.S_mo_327887_c2

open OMA.S_mo_327887_c2 Real MeasureTheory Set Filter Topology
noncomputable section

private def heatSlope (t x y : ℝ) := gaussian t x y * (-(y - x) / (2 * t))

private def lap (t x y : ℝ) :=
  gaussian t x y * (-(y - x) / (2 * t)) * (-(y - x) / (2 * t)) +
  gaussian t x y * (-1 / (2 * t))

private theorem spaceD (t x y : ℝ) :
    HasDerivAt (gaussian t x) (heatSlope t x y) y := by
  have h := (((((hasDerivAt_id' y).sub_const x).fun_pow 2).const_mul
    (-(1 / (4 * t)))).exp).div_const (√π * (2 * √t))
  convert h using 1 <;> try rfl
  unfold heatSlope gaussian
  norm_num
  ring

private theorem spaceDD (t x y : ℝ) :
    HasDerivAt (heatSlope t x) (lap t x y) y := by
  exact (spaceD t x y).fun_mul (((hasDerivAt_id' y).sub_const x).neg.div_const (2*t))

private theorem timeD {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => gaussian s x y) (lap t x y) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_id' t).const_mul 4)
    (by dsimp; positivity)
  have d := (((hasDerivAt_id' t).sqrt ht.ne').const_mul 2).const_mul (√π)
  have e := (h.neg.mul_const ((y-x)^2)).exp.fun_div d (by dsimp; positivity)
  convert e using 1 <;> try rfl
  unfold lap gaussian
  dsimp
  have hs := Real.sq_sqrt ht.le
  have hp : 0 < √t := by positivity
  field_simp
  ring_nf
  grind

private def D (t x y : ℝ) := heatSlope t x y + heatSlope t (-x) y
private def L (t x y : ℝ) := lap t x y + lap t (-x) y

private theorem firstD (t x y : ℝ) : HasDerivAt (reflected t x) (D t x y) y :=
  (spaceD t x y).fun_add (spaceD t (-x) y)

private theorem secondD (t x y : ℝ) : HasDerivAt (D t x) (L t x y) y :=
  (spaceDD t x y).fun_add (spaceDD t (-x) y)

private theorem edge (t x : ℝ) : HasDerivAt (reflected t x) 0 0 := by
  have h := firstD t x 0
  rw [show D t x 0 = 0 by simp [D, heatSlope, gaussian]; ring] at h
  exact h

private def rho (z : ℝ) := exp (-(1 : ℝ) * z^2) / √π

private theorem rhoInt : Integrable rho :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).div_const _

private theorem rhoMass : (∫ z, rho z) = 1 := by
  unfold rho
  rw [integral_div, integral_gaussian, div_one, div_self (by positivity)]

private def avg (f : ℝ → ℝ) := ∫ z, rho z * f z

private theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  unfold avg
  rw [integral_mul_const, rhoMass, one_mul]

private theorem estimate {f : ℝ → ℝ} {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C) (z : ℝ) :
    ‖rho z * f z‖ ≤ rho z * C := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (show 0 < rho z by unfold rho; positivity)]
  exact mul_le_mul_of_nonneg_left (h z) (by unfold rho; positivity)

private theorem avg_bound {f : ℝ → ℝ} {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C) :
    ‖avg f‖ ≤ C := by
  exact (norm_integral_le_of_norm_le (rhoInt.mul_const C)
    (Eventually.of_forall (estimate h))).trans (avg_const C).le

private theorem avg_cont {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → ℝ → ℝ} {C : ℝ} (hc : ∀ x, Continuous (f x))
    (hp : ∀ z, Continuous (fun x => f x z)) (hb : ∀ x z, ‖f x z‖ ≤ C) :
    Continuous (fun x => avg (f x)) := by
  apply continuous_of_dominated (F := fun x z => rho z * f x z)
    _ _ (rhoInt.mul_const C)
  · exact Eventually.of_forall fun z => (hp z).const_mul _
  · exact fun x => rhoInt.aestronglyMeasurable.mul (hc x).aestronglyMeasurable
  · exact fun x => Eventually.of_forall (estimate (hb x))

private def sample (t x z : ℝ) := |x + (2 * √t) * z|

private theorem foldIntegral {t : ℝ} (ht : 0 < t) (x : ℝ)
    (f : ℝ → ℝ) (hc : Continuous f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    (∫ y in Ioi (0 : ℝ), reflected t x y * f y) =
      avg (fun z => f (sample t x z)) := by
  let F := fun y => gaussian t x y * f |y|
  have hg : Integrable (gaussian t x) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).comp_sub_right x).div_const _
  have hi : Integrable F := by
    simp only [F, mul_comm (gaussian _ _ _)]
    exact hg.bdd_mul (hc.comp continuous_abs).aestronglyMeasurable
      (Eventually.of_forall fun y => hb |y|)
  calc
    _ = ∫ y in Ioi (0 : ℝ), F y + F (-y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have h : 0 < y := hy
      simp only [F, reflected, abs_neg, abs_of_pos h, add_mul, gaussian,
        show -y - x = -(y - -x) by ring, neg_sq]
    _ = ∫ y, F y := by
      rw [integral_add hi.integrableOn hi.comp_neg.integrableOn,
        integral_comp_neg_Ioi, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]
    _ = (2 * √t) * ∫ z, F (x + (2 * √t) * z) := by
      rw [Measure.integral_comp_mul_left (fun w => F (x + w)),
        integral_add_left_eq_self, smul_eq_mul, abs_of_pos (by positivity)]
      field_simp
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have he : -(1 / (4 * t)) * (x + 2 * √t * z - x)^2 = -(1 : ℝ) * z^2 := by
        rw [add_sub_cancel_left, mul_pow, mul_pow, Real.sq_sqrt ht.le]
        field_simp
        ring
      dsimp [F, gaussian, rho, sample]
      rw [he]
      field_simp

private def action (a b : ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) :=
  avg (fun z => avg (fun w => f (sample t a z, sample t b w)))

private theorem formula (a b : ℝ) {t : ℝ} (ht : 0 < t)
    (f : ℝ × ℝ → ℝ) (hc : Continuous f) {C : ℝ} (hb : ∀ p, ‖f p‖ ≤ C) :
    (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), kernel t a b u v * f (u,v)) =
      action a b f t := by
  let g := fun u => avg (fun w => f (u, sample t b w))
  have hg : Continuous g := by
    apply avg_cont (C := C) (f := fun u w => f (u, sample t b w))
    · intro u
      unfold sample
      fun_prop
    · intro w
      fun_prop
    · exact fun u w => hb _
  have hgB : ∀ u, ‖g u‖ ≤ C := fun u => avg_bound fun w => hb _
  refine Eq.trans ?_ (foldIntegral ht a g hg hgB)
  apply integral_congr_ae
  filter_upwards with u
  simp only [kernel, mul_assoc, integral_const_mul]
  exact congrArg (reflected t a u * ·)
    (foldIntegral ht b (fun v => f (u,v)) (by fun_prop) (C := C) (fun v => hb _))

private theorem action_cont (a b : ℝ) (f : ℝ × ℝ → ℝ)
    (hc : Continuous f) {C : ℝ} (hb : ∀ p, ‖f p‖ ≤ C) :
    Continuous (action a b f) := by
  unfold action
  refine avg_cont (C := C) ?_ ?_ (fun t z => avg_bound fun w => hb _)
  · intro t
    refine avg_cont (C := C) ?_ ?_ (fun z w => hb _)
    · intro z
      unfold sample
      fun_prop
    · intro w
      unfold sample
      fun_prop
  · intro z
    refine avg_cont (C := C) ?_ ?_ (fun t w => hb _)
    · intro t
      unfold sample
      fun_prop
    · intro w
      unfold sample
      fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_327887_c2.main := by
  intro a b ha hb
  constructor
  · intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v
      have hu := fun z => (firstD t a z).mul_const (reflected t b v)
      have hv := fun z => (firstD t b z).const_mul (reflected t a u)
      have du : deriv (fun z => kernel t a b z v) =
          fun z => D t a z * reflected t b v := funext fun z => (hu z).deriv
      have dv : deriv (fun z => kernel t a b u z) =
          fun z => reflected t a u * D t b z := funext fun z => (hv z).deriv
      have huu := (secondD t a u).mul_const (reflected t b v)
      have hvv := (secondD t b v).const_mul (reflected t a u)
      rw [du, dv, huu.deriv, hvv.deriv]
      refine ⟨?_, (hu u).differentiableAt, (hv v).differentiableAt,
        huu.differentiableAt, hvv.differentiableAt, ?_⟩
      · unfold kernel reflected gaussian
        positivity
      · exact ((timeD ht a u).fun_add (timeD ht (-a) u)).fun_mul
          ((timeD ht b v).fun_add (timeD ht (-b) v))
    · intro v
      simpa only [kernel, zero_mul] using (edge t a).mul_const (reflected t b v)
    · intro u
      simpa only [kernel, mul_zero] using (edge t b).const_mul (reflected t a u)
    · simpa only [mul_one, action, avg_const] using
        formula a b ht (fun _ => 1) continuous_const (C := 1) (by simp)
  · rintro f hc ⟨C, hC⟩
    have h : Tendsto (action a b f) (𝓝[>] 0) (𝓝 (action a b f 0)) :=
      (action_cont a b f hc hC).continuousAt.continuousWithinAt
    rw [show action a b f 0 = f (a,b) by
      simp [action, sample, abs_of_nonneg ha, abs_of_nonneg hb, avg_const]] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (formula a b ht f hc hC).symm

end
