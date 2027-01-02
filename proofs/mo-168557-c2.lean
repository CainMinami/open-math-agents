import OMAStatements.S_mo_168557_c2
import Mathlib
noncomputable section
open MeasureTheory OMA.S_mo_168557_c2
open scoped Real Topology ComplexConjugate

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, Circle.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_neg (a : ℝ) : conj (phase a) = phase (-a) := by
  rw [phase, phase, Circle.exp_neg, Circle.coe_inv_eq_conj]

private theorem phase_cos (a : ℝ) : phase a + phase (-a) = ↑(2 * Real.cos a) := by
  simp [phase, Complex.two_cos, -Circle.exp_neg]

private theorem phase_deriv (r x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (r * t)) ((r : ℂ) * Complex.I * phase (r * x)) x := by
  simp only [phase, Circle.coe_exp]
  convert! (((hasDerivAt_id' x).const_mul r).ofReal_comp.mul_const Complex.I).cexp using 1
  simp [mul_comm]

private theorem no_period (θ : ℝ) (hθ : Irrational θ) (d : ℤ)
    (hd : Function.Periodic (potential θ 0) d) : d = 0 := by
  by_contra h
  have e := hd 0
  simp [potential] at e
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp e
  exact (hθ.mul_intCast h).ne_int m (mul_left_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity)
    (by linear_combination -hm))

private theorem bloch_eq (θ k : ℝ) (c : ℤ → ℂ) :
    magnetic θ (bloch k c) = bloch k (harper θ k c) := by
  funext n m
  simp only [magnetic, bloch, harper, potential, ← phase_cos]
  push_cast
  simp only [mul_add, mul_one, sub_eq_add_neg, phase_add, neg_add, neg_neg]
  ring_nf

private theorem cocycle (θ h : ℝ) (p q r : Mode) :
    twist θ h p q * twist θ h (p + q) r = twist θ h q r * twist θ h p (q + r) := by
  simp only [twist, ← phase_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring_nf

private theorem dx_eq (a : Poly) (x y : ℝ) : deriv (fun u => symbol a u y) x =
    ∑ p ∈ a.support, a p * (p.1 * Complex.I * wave p x y) :=
  (HasDerivAt.fun_sum fun p _ => (((phase_deriv p.1 x).mul_const (phase (-p.2 * y))).const_mul
    (a p)).congr_deriv (by unfold wave; push_cast; ring)).deriv

private theorem dy_eq (a : Poly) (x y : ℝ) : deriv (symbol a x) y =
    ∑ p ∈ a.support, a p * (-p.2 * Complex.I * wave p x y) :=
  (HasDerivAt.fun_sum fun p _ => (((phase_deriv (-p.2) y).const_mul (phase (p.1 * x))).const_mul
    (a p)).congr_deriv (by unfold wave; push_cast; ring)).deriv

private theorem starProd_zero (θ : ℝ) (a b : Poly) (x y : ℝ) :
    starProd θ 0 a b x y = symbol a x y * symbol b x y := by
  simp only [starProd, symbol, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [wave, twist, zero_mul, phase_zero, Prod.fst_add, Prod.snd_add, Int.cast_add, neg_add,
    add_mul, phase_add]
  ring

private theorem star_deriv (θ : ℝ) (a b : Poly) (x y : ℝ) :
    HasDerivAt (fun h => starProd θ h a b x y)
      (Complex.I * poisson θ (symbol a) (symbol b) x y / 2) 0 := by
  unfold starProd poisson
  rw [dx_eq, dy_eq, dy_eq, dx_eq, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  refine .fun_sum fun p _ => .fun_sum fun q _ => ?_
  have hr : HasDerivAt (fun h => twist θ h p q)
      ((θ : ℂ) * ((p.1 : ℂ) * q.2 - (p.2 : ℂ) * q.1) / 2 * Complex.I) 0 := by
    simpa [twist, mul_comm, phase_zero] using
      phase_deriv (θ * ((p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1) / 2) 0
  refine ((hr.const_mul (a p * b q)).mul_const (wave (p + q) x y)).congr_deriv ?_
  simp only [wave, Prod.fst_add, Prod.snd_add, Int.cast_add, neg_add, add_mul, phase_add]
  ring_nf
  simp [Complex.I_pow_three]
  ring

private theorem comm_deriv (θ : ℝ) (a b : Poly) (x y : ℝ) :
    HasDerivAt (fun h => starProd θ h a b x y - starProd θ h b a x y)
      (Complex.I * poisson θ (symbol a) (symbol b) x y) 0 := by
  convert! (star_deriv θ a b x y).sub (star_deriv θ b a x y) using 1
  unfold poisson
  ring

private theorem star_analytic (θ : ℝ) (a b : Poly) (x y : ℝ) :
    AnalyticAt ℝ (fun h => starProd θ h a b x y) 0 := by
  have A (r : ℝ) : AnalyticAt ℝ (fun t : ℝ => phase (t * r)) 0 :=
    (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.analyticAt _).comp (by fun_prop : AnalyticAt ℝ (· * r) 0)).mul
        analyticAt_const)
  exact Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q _ =>
    (analyticAt_const.mul (A _)).mul analyticAt_const

private theorem comm_remainder (θ : ℝ) (a b : Poly) (x y : ℝ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun h => starProd θ h a b x y - starProd θ h b a x y -
        (h : ℂ) * (Complex.I * poisson θ (symbol a) (symbol b) x y))
      (fun h => h ^ 2) := by
  obtain ⟨p, hp⟩ := (star_analytic θ a b x y).sub (star_analytic θ b a x y)
  have hz : p.coeff 0 = 0 := by
    simp [FormalMultilinearSeries.coeff, hp.coeff_zero, starProd_zero, mul_comm]
  have hd : p.coeff 1 = _ := hp.hasDerivAt.unique (comm_deriv θ a b x y)
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hz, hd]
    using hp.isBigO_sub_partialSum_pow 2

private def shift (θ h : ℝ) (p : Mode) : ℝ := -(h * θ * p.2)

private def angle (θ h : ℝ) (p : Mode) : ℝ := -(h * θ * p.1 * p.2 / 2)

private theorem op_memLp (θ h : ℝ) (p : Mode) (f : K) :
    MemLp (fun x => phase (angle θ h p) * fourier p.1 x * f ((shift θ h p : T) + x)) 2 μ :=
  have g := (Lp.memLp f).comp_measurePreserving (measurePreserving_add_left μ (shift θ h p : T))
  g.congr_norm (.mul (Continuous.aestronglyMeasurable (by fun_prop)) g.1)
    (.of_forall fun x => by simp [phase, Circle.norm_coe])

private def op (θ h : ℝ) (p : Mode) : K →ₗᵢ[ℂ] K :=
  have m := measurePreserving_add_left μ (shift θ h p : T)
  { toFun := fun f => (op_memLp θ h p f).toLp
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ <| (m.quasiMeasurePreserving.ae (Lp.coeFn_add f g)).mono
        fun x hx => (congrArg _ hx).trans (mul_add _ _ _)
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ <| (m.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)).mono
        fun x hx => (congrArg _ hx).trans (mul_left_comm _ _ _)
    norm_map' := fun f => (Lp.norm_toLp _ (op_memLp θ h p f)).trans <| congrArg _ <|
      (eLpNorm_congr_norm_ae (.of_forall fun x => by simp [phase, Circle.norm_coe])).trans <|
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) m }

private theorem op_ae (θ h : ℝ) (p : Mode) (f : K) :
    ∀ᵐ x ∂μ, op θ h p f x = phase (angle θ h p) * fourier p.1 x * f ((shift θ h p : T) + x) :=
  (op_memLp θ h p f).coeFn_toLp

private theorem fourier_translate (n : ℤ) (r : ℝ) (x : T) :
    fourier n ((r : T) + x) = phase (n * r) * fourier n x := by
  rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, ← QuotientAddGroup.mk_zsmul,
    AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, zsmul_eq_mul]
  rfl

private theorem op_mul (θ h : ℝ) (p q : Mode) (f : K) :
    op θ h p (op θ h q f) = twist θ h p q • op θ h (p + q) f := by
  have hs : (shift θ h q : T) + (shift θ h p : T) = (shift θ h (p + q) : T) := by
    rw [← AddCircle.coe_add]; congr 1; simp [shift]; ring
  have hc : phase (angle θ h p) * phase (angle θ h q) * phase (q.1 * shift θ h p) =
      twist θ h p q * phase (angle θ h (p + q)) := by
    simp only [twist, angle, shift, ← phase_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring_nf
  apply Lp.ext
  filter_upwards [op_ae θ h p (op θ h q f),
    (measurePreserving_add_left μ (shift θ h p : T)).quasiMeasurePreserving.ae (op_ae θ h q f),
    Lp.coeFn_smul (twist θ h p q) (op θ h (p + q) f), op_ae θ h (p + q) f]
    with x hp hq hsm hpq
  rw [hp, hq, hsm, Pi.smul_apply, hpq, fourier_translate, ← add_assoc, hs, Prod.fst_add,
    fourier_add, smul_eq_mul]
  linear_combination fourier p.1 x * fourier q.1 x * f ((shift θ h (p + q) : T) + x) * hc

private def weyl (θ h : ℝ) (p : Mode) : K ≃ₗᵢ[ℂ] K :=
  .ofSurjective (op θ h p) fun f => ⟨op θ h (-p) f, by
    rw [op_mul, add_neg_cancel, show twist θ h p (-p) = 1 by simp [twist, mul_comm, phase_zero],
      one_smul]
    exact Lp.ext ((op_ae θ h 0 f).mono fun x hx => hx.trans (by simp [angle, shift, phase_zero]))⟩

private abbrev position (θ : ℝ) := weyl θ (2 * π) (1, 0)
private abbrev torusRot (θ : ℝ) := weyl θ (2 * π) (0, 1)

private theorem pos_ae (θ : ℝ) (f : K) :
    ∀ᵐ x ∂μ, position θ f x = (AddCircle.toCircle x : ℂ) * f x :=
  (op_ae θ (2 * π) (1, 0) f).mono fun x hx => hx.trans (by simp [angle, shift, phase_zero])

private theorem torusRot_ae (θ : ℝ) (f : K) :
    ∀ᵐ x ∂μ, torusRot θ f x = f ((↑(-(2 * π * θ) : ℝ) : T) + x) :=
  (op_ae θ (2 * π) (0, 1) f).mono fun x hx => hx.trans (by simp [angle, shift, phase_zero])

private theorem uv_relation (θ : ℝ) (f : K) :
    position θ (torusRot θ f) = phase (2 * π * θ) • torusRot θ (position θ f) := by
  change op _ _ _ (op _ _ _ _) = _ • op _ _ _ (op _ _ _ _)
  rw [op_mul, op_mul, smul_smul, add_comm ((1, 0) : Mode)]
  simp only [twist, ← phase_add]
  norm_num
  ring_nf

private abbrev ket (n : ℤ) : K := fourierLp 2 n

private theorem ket_ae (n : ℤ) : ∀ᵐ x ∂μ, ket n x = fourier n x :=
  @coeFn_fourierLp (2 * π) circlePeriod 2 _ n

private theorem pos_ket (θ : ℝ) (n : ℤ) : position θ (ket n) = ket (n + 1) := by
  apply Lp.ext
  filter_upwards [pos_ae θ (ket n), ket_ae n, ket_ae (n + 1)] with x hx hn hm
  rw [hx, hn, hm, fourier_add, fourier_one, mul_comm]

private theorem inv_pos_ket (θ : ℝ) (n : ℤ) : (position θ).symm (ket n) = ket (n - 1) := by
  apply (position θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, pos_ket, sub_add_cancel]

private theorem rot_ket (θ : ℝ) (n : ℤ) :
    torusRot θ (ket n) = phase (-(2 * π * θ * n)) • ket n := by
  apply Lp.ext
  filter_upwards [torusRot_ae θ (ket n),
    (measurePreserving_add_left μ (↑(-(2 * π * θ) : ℝ) : T)).quasiMeasurePreserving.ae (ket_ae n),
    Lp.coeFn_smul (phase (-(2 * π * θ * n))) (ket n), ket_ae n] with x hx hn hs he
  rw [hx, hn, hs, Pi.smul_apply, he, fourier_translate, smul_eq_mul]
  ring_nf

private theorem inv_rot_ket (θ : ℝ) (n : ℤ) :
    (torusRot θ).symm (ket n) = phase (2 * π * θ * n) • ket n := by
  apply (torusRot θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, rot_ket, smul_smul,
    ← phase_add, add_neg_cancel, phase_zero, one_smul]

private def ham (θ k : ℝ) : K →L[ℂ] K :=
  (position θ : K →L[ℂ] K) + (position θ : K →L[ℂ] K).adjoint +
    phase k • (torusRot θ : K →L[ℂ] K) + phase (-k) • (torusRot θ : K →L[ℂ] K).adjoint

private theorem ham_self (θ k : ℝ) : (ham θ k).adjoint = ham θ k := by
  unfold ham
  simp only [map_add, ContinuousLinearMap.adjoint_adjoint, map_smulₛₗ, phase_neg, neg_neg]
  abel

private theorem ham_ket (θ k : ℝ) (n : ℤ) :
    ham θ k (ket n) = ket (n - 1) + ket (n + 1) + (potential θ k n : ℂ) • ket n := by
  unfold ham
  simp only [add_apply, smul_apply, LinearIsometryEquiv.adjoint_eq_symm]
  change position θ (ket n) + (position θ).symm (ket n) +
    phase k • torusRot θ (ket n) + phase (-k) • (torusRot θ).symm (ket n) = _
  rw [pos_ket, inv_pos_ket, rot_ket, inv_rot_ket, potential, ← phase_cos, add_smul, smul_smul,
    smul_smul, ← phase_add, ← phase_add, neg_sub, ← sub_eq_add_neg, neg_add_eq_sub]
  abel

private theorem ham_coeff (θ k : ℝ) (f : K) (n : ℤ) :
    fourierBasis.repr (ham θ k f) n = harper θ k (fourierBasis.repr f) n := by
  simp only [harper, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rw [← ContinuousLinearMap.adjoint_inner_left, ham_self]
  change inner ℂ (ham θ k (ket n)) f = _
  rw [ham_ket, inner_add_left, inner_add_left, inner_smul_left]
  simp [ket]

theorem OMA.solution : type_of% @OMA.S_mo_168557_c2.main := by
  intro θ hθ
  exact ⟨weyl θ, position θ, torusRot θ, ham θ, rfl, rfl, pos_ae θ, torusRot_ae θ,
    uv_relation θ, fun k => ⟨rfl, ham_self θ k, ham_coeff θ k⟩, bloch_eq θ, no_period θ hθ,
    op_mul θ, cocycle θ, fun a b x y => ⟨starProd_zero θ a b x y, comm_deriv θ a b x y,
      comm_remainder θ a b x y⟩⟩

end
