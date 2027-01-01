import OMAStatements.S_mo_379337
import Mathlib

/-! The statements are proved part by part, as in the previous proof. New: `deriv_comp_mul_left` gives the scaling rule without a case on differentiability;
the expanded form of the operator is compared summand by summand; the catenoid profile is `a * arcosh (r / a)`; catenoid, helicoid and Simons cone are
closed by `simp` and `grind`; and the strict convexity of the area integrand is Cauchy-Schwarz together with `0 < |p - q|²`. -/

open OMA.S_mo_379337 Real Finset Function Set
open OMA.S_mo_379337 renaming pDeriv → P, areaInt → Q

variable {n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

theorem z (h : DifferentiableAt ℝ f x) i : P n i f x = fderiv ℝ f x (Pi.single i 1) :=
  (h.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update x i _) (by simp)).deriv

theorem s i l : P n i (fun y ↦ f (l • y)) x = l * P n i f (l • x) := by
  simpa [P, ← update_smul] using deriv_comp_mul_left l (fun t ↦ f (update (l • x) i t)) (x i)

theorem OMA.solution : type_of% @OMA.S_mo_379337.main := by
  refine ⟨fun n u x a c l b ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun a s t r h ↦ ?_, fun c s t h ↦ ?_, fun k x t ↦ ?_, fun n V α r q R ↦ ⟨?_, ?_⟩, fun n p q ↦ (and_iff_right_of_imp fun v ↦ ?_).2 fun h ↦ ?_⟩
  · have g i : P n i (fun y ↦ a + ∑ j, b j * y j) = fun _ ↦ b i := by
      ext
      simp (disch := fun_prop) [z, fderiv_fun_sum, fderiv_const_mul, fderiv_apply, Pi.single_apply]
    simp [minSurfOp, gradSq, g]
    simp [P]
  · simp [minSurfOp, gradSq, P]
  · simp [minSurfOp, gradSq, P, neg_div]
  · intro h
    have g i : P n i (fun y ↦ l⁻¹ * u (l • y)) = fun y ↦ P n i u (l • y) := by
      ext
      simpa [P, h.ne'] using s (f := fun y ↦ l⁻¹ * u y) i l
    simp [minSurfOp, gradSq, g, mul_sum, ← s]
  · intro h
    have e i : Differentiable ℝ (P n i u) := by
      have := (h.fderiv_right le_rfl).differentiable one_ne_zero
      rw [funext fun x ↦ z (h.differentiable two_ne_zero x) i]
      fun_prop
    have N : 0 < 1 + ∑ j, P n j u x ^ 2 := by positivity
    have D i j : HasDerivAt _ (P n i (P n j u) x) _ := ((e j _).comp _ (hasDerivAt_update x i _).differentiableAt).hasDerivAt
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ ↦ ((D i i).fun_div (.sqrt (.const_add 1 (.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (D i j).fun_pow 2)) (by simp [N.ne'])) (by simp [(sqrt_pos.2 N).ne'])).deriv.trans ?_
    simp [gradSq, mul_assoc, ← mul_sum, rpow_div_two_eq_sqrt _ N.le]
    field_simp
    grind [sq_sqrt N.le]
  · have := cosh_sq s
    have := sin_sq_add_cos_sq t
    refine ⟨?_, ?_, ?_, ?_, fun k ↦ ?_⟩
    on_goal 5 =>
      refine (Filter.eventuallyEq_of_mem (Ioi_mem_nhds k) fun x (y : a < x) ↦ ?_).deriv_eq.trans (deriv_const r a)
      have m := (one_lt_div h).2 y
      have w : 0 < (x / a) ^ 2 - 1 := by nlinarith
      have t := (((hasDerivAt_arcosh m).comp x ((hasDerivAt_id x).div_const a)).const_mul a).deriv
      have := sq_sqrt w.le
      have := sqrt_pos.2 w
      have := h.trans y
      erw [t]
      generalize √((x / a) ^ 2 - 1) = w at *
      rw [show √(1 + (a * (w⁻¹ * (1 / a))) ^ 2) = x / (a * w) by
        rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
        grind]
      field_simp
    all_goals
      simp [catenoid, Fin.sum_univ_three, Fin.forall_fin_succ]
      try grind
  · have := sq_sqrt (by positivity : 0 ≤ s ^ 2 + c ^ 2)
    have := sin_sq_add_cos_sq t
    and_intros <;> simp [helicoid, helicoidN, Fin.sum_univ_three] <;> try field_simp
    all_goals grind [sq_pos_of_ne_zero]
  · and_intros
    on_goal 6 =>
      intro h
      obtain _ | _ | _ | _ | k := k <;> norm_num at *
      nlinarith
    all_goals simp [simonsF, simonsGrad, simonsHessQuad, funext_iff, mul_pow, ← mul_sum]
    all_goals grind
  · intro a b d e f
    have e := e.differentiableOn one_ne_zero
    have D : DifferentiableOn ℝ (fun x ↦ V x / x ^ n) (Icc r q) := .div e (by fun_prop) fun x y ↦ by
      have := a.trans_le y.1
      positivity
    refine monotoneOn_of_deriv_nonneg (convex_Icc r q) D.continuousOn (D.mono interior_subset) (fun x y ↦ ?_) (by simpa) (by simpa) b
    · rw [interior_Icc] at y
      have := f x (Ioo_subset_Icc_self y)
      have := a.trans y.1
      rw [deriv_fun_div (e.differentiableAt (Icc_mem_nhds y.1 y.2)) (by fun_prop) (by positivity)]
      cases n
      · simp_all
      simp at *
      apply div_nonneg _ (by positivity)
      rw [pow_succ]
      nlinarith [pow_pos ‹0 < x› ‹ℕ›]
  · intro h _
    cases n <;> split_ifs <;> simp_all <;> field_simp
  · by_cases h : p = q
    · simp [h]
    exact (v h).le
  have b : 0 < ∑ i, (p i - q i) ^ 2 := by simpa [dotProduct, sq] using Matrix.dotProduct_star_self_pos_iff.2 (sub_ne_zero.2 h)
  have r (p : Fin n → ℝ) : 0 < Q n p ∧ Q n p ^ 2 = 1 + ∑ i, p i ^ 2 := ⟨sqrt_pos.2 (by positivity), sq_sqrt (by positivity)⟩
  have ⟨A, C⟩ := r p
  have ⟨B, D⟩ := r q
  simp [sub_sq, sum_add_distrib, mul_assoc, ← mul_sum] at b
  have : 1 + ∑ i, p i * q i < Q n p * Q n q := by
    by_contra!
    nlinarith [mul_pos A B, sum_mul_sq_le_sq_mul_sq univ p q]
  field_simp
  simp [mul_sub]
  grind
