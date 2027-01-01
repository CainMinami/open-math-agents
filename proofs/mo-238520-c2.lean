import OMAStatements.S_mo_238520_c2

open OMA.S_mo_238520_c2
open scoped ContDiff Topology
open Manifold Filter

namespace Yamabe4

noncomputable section

variable {f h : Space → ℝ} {x : Space} {g : Coeff}

lemma diff_d (hf : ContDiffAt ℝ 2 f x) (i : Idx) : DifferentiableAt ℝ (d i f) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (hd.clm_apply contDiffAt_const).differentiableAt one_ne_zero

lemma potential (A : Matrix Idx Idx ℝ) (v R q u : ℝ) (p : Space) :
    deriv (fun z => lagrangian A v R q z p) u = v * (R / 6 * u + q * u^3) := by
  have hu := hasDerivAt_id' u
  have hu' := (((hu.pow 2).const_mul (R / 12)).add
    ((hu.pow 4).const_mul (q / 4))).const_mul v
  unfold lagrangian
  rw [deriv_const_add]
  refine hu'.deriv.trans ?_
  norm_num only
  ring

lemma momentum (A : Matrix Idx Idx ℝ) (v R q u : ℝ) (p : Space) (i : Idx) :
    deriv (fun t => lagrangian A v R q u
      (fun j => p j + t * (if j = i then 1 else 0))) 0 =
    ((∑ k, A i k * p k) + ∑ j, A j i * p j) / 2 := by
  have hp (j : Idx) : HasDerivAt (fun t : ℝ => p j + t * (if j = i then 1 else 0))
      (if j = i then 1 else 0) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
      (if j = i then (1 : ℝ) else 0)).const_add (p j))
  have hs : HasDerivAt (fun t : ℝ => ∑ j, ∑ k, A j k *
      (p j + t * (if j = i then 1 else 0)) * (p k + t * (if k = i then 1 else 0)))
      (∑ j, ∑ k, (A j k * (if j = i then 1 else 0) * p k +
        A j k * p j * (if k = i then 1 else 0))) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [zero_mul, add_zero] using! (((hp j).const_mul (A j k)).mul (hp k))
  unfold lagrangian
  rw [deriv_add_const, (hs.div_const 2).deriv]
  simp [Finset.sum_add_distrib, mul_ite, ite_mul]

lemma flux {a : Idx → Space → ℝ} (ha : ∀ j, HasFDerivAt (𝕜 := ℝ) (a j) 0 x)
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (𝕜 := ℝ) (fun y => ∑ j, a j y * grad f y j)
      (∑ j, a j x • fderiv ℝ (d j f) x) x := by
  apply HasFDerivAt.fun_sum
  intro j _
  simpa only [smul_zero, add_zero] using! ((ha j).mul (diff_d hf j).hasFDerivAt)

lemma euler_diagonal (A : Coeff) (v R : Space → ℝ) (q : ℝ) (s : Space)
    (hA : A x = Matrix.diagonal s)
    (hA' : ∀ i j, HasFDerivAt (𝕜 := ℝ) (fun y => A y i j) 0 x) (hf : ContDiffAt ℝ 2 f x) :
    euler A v R q f x =
      v x * (R x / 6 * f x + q * (f x)^3) - ∑ i, s i * d i (d i f) x := by
  unfold euler
  rw [potential]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [momentum]
  have hrow := flux (a := fun j y => A y i j) (hA' i) hf
  have hcol := flux (a := fun j y => A y j i) (fun j => hA' j i) hf
  simp [hA, Matrix.diagonal_apply, ite_smul] at hrow hcol
  have ht := (hrow.add hcol).mul_const (2 : ℝ)⁻¹
  simp only [Pi.add_apply] at ht
  simp only [div_eq_mul_inv, d, ht.fderiv, add_apply,
    smul_apply, smul_eq_mul]
  ring

/- In a normal chart the densitized inverse metric itself has vanishing
first derivative. Verify this directly via the determinant and cofactors. -/
lemma det_zero_derivative (a : Coeff)
    (ha : ∀ i j, HasFDerivAt (𝕜 := ℝ) (fun y => a y i j) 0 x) :
    HasFDerivAt (𝕜 := ℝ) (fun y => (a y).det) 0 x := by
  have hp (σ : Equiv.Perm Idx) :
      HasFDerivAt (𝕜 := ℝ) (fun y => ∏ i, a y (σ i) i) 0 x := by
    simpa only [smul_zero, Finset.sum_const_zero] using!
      (HasFDerivAt.finsetProd (u := Finset.univ)
        (g := fun i y => a y (σ i) i) (g' := fun _ => 0) (fun i _ => ha (σ i) i))
  have hs (σ : Equiv.Perm Idx) :
      HasFDerivAt (𝕜 := ℝ) (fun y => (↑(Equiv.Perm.sign σ) : ℤ) *
        ∏ i, a y (σ i) i) 0 x := by
    simpa only [smul_zero] using (hp σ).const_mul ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)
  simp_rw [Matrix.det_apply']
  simpa only [Finset.sum_const_zero] using!
    (HasFDerivAt.fun_sum (u := Finset.univ) (A' := fun _ => 0)
      (fun σ _ => hs σ))

lemma weight_derivative (hg : NormalAt g x) (i j : Idx) :
    HasFDerivAt (𝕜 := ℝ) (fun y => weight g y i j) 0 x := by
  have hd := det_zero_derivative g (x := x) (fun k l => (hg.2 k l).2)
  have hn : (g x).det ≠ 0 := by simp [hg.1]
  have hv := hd.sqrt hn
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hd
  have hc : HasFDerivAt (𝕜 := ℝ) (fun y => (g y).adjugate i j) 0 x := by
    simp_rw [Matrix.adjugate_apply]
    apply det_zero_derivative (fun y => (g y).updateRow j (Pi.single i 1))
    intro k l
    by_cases h : k = j
    · simp only [h, Matrix.updateRow_self]
      exact hasFDerivAt_const _ _
    · simp only [Matrix.updateRow_ne h]
      exact (hg.2 k l).2
  simp only [weight, volume, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv]
  simpa only [smul_zero, add_zero, Function.comp_def] using! (hv.mul (hi.mul hc))

lemma euclidean (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (q : ℝ) :
    euler (weight g) (volume g) (scalar g) q f x =
      scalar g x / 6 * f x + q * (f x)^3 - ∑ i, d i (d i f) x := by
  have hv : volume g x = 1 := by simp [volume, hg.1]
  have ha : weight g x = Matrix.diagonal (fun _ => 1) := by
    simp [weight, hv, hg.1]
  rw [euler_diagonal _ _ _ _ _ ha (weight_derivative hg) hf]
  simp [hv]

lemma lorentz (hf : ContDiffAt ℝ 2 f x) (q : ℝ) :
    euler minkowski (fun _ => 1) (fun _ => 0) q f x = wave f x + q * (f x)^3 := by
  rw [euler_diagonal (x := x) minkowski _ _ _ (fun i => if i = 0 then -1 else 1) rfl
    (fun i j => hasFDerivAt_const _ _) hf]
  simp [wave, Fin.sum_univ_succ]
  ring

/- The first and second derivatives of the rescaled metric. -/
lemma d_mul (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (i : Idx) :
    d i (fun y => f y * h y) x = f x * d i h x + h x * d i f x := by
  simp [d, fderiv_fun_mul hf hh]

lemma dd_mul (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (i j : Idx) :
    d i (d j (fun y => f y * h y)) x =
    f x * d i (d j h) x + d j h x * d i f x +
    (h x * d i (d j f) x + d j f x * d i h x) := by
  have he : d j (fun y => f y * h y) =ᶠ[𝓝 x]
      fun y => f y * d j h y + h y * d j f y := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with y hy hz
    exact d_mul (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)) j
  have hf' := hf.differentiableAt (by norm_num)
  have hh' := hh.differentiableAt (by norm_num)
  have h1 := diff_d hf j
  have h2 := diff_d hh j
  have h3 : DifferentiableAt ℝ (fun y => f y * d j h y) x := hf'.mul h2
  have h4 : DifferentiableAt ℝ (fun y => h y * d j f y) x := hh'.mul h1
  rw [d, he.fderiv_eq (𝕜 := ℝ), fderiv_fun_add h3 h4, add_apply]
  exact congrArg₂ (· + ·) (d_mul hf' h2 i) (d_mul hh' h1 i)

lemma normal_d (hg : NormalAt g x) (i a b : Idx) :
    d i (fun y => g y a b) x = 0 := by
  simp [d, (hg.2 a b).2.fderiv]

lemma scale_d (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (i a b : Idx) :
    d i (fun y => rescale g f y a b) x =
      2 * f x * d i f x * (if a = b then 1 else 0) := by
  have hf' := hf.differentiableAt (by norm_num)
  simp only [rescale, Matrix.smul_apply, smul_eq_mul, pow_two]
  rw [d_mul (f := fun y => f y * f y) (hf'.mul hf') (hg.2 a b).2.differentiableAt, normal_d hg, hg.1,
    Matrix.one_apply, d_mul hf' hf']
  ring

lemma scale_dd (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (i j a b : Idx) :
    d i (d j (fun y => rescale g f y a b)) x =
      (f x)^2 * d i (d j (fun y => g y a b)) x +
      2 * (f x * d i (d j f) x + d i f x * d j f x) * (if a = b then 1 else 0) := by
  simp only [rescale, Matrix.smul_apply, smul_eq_mul, pow_two]
  rw [dd_mul (hf.mul hf) (hg.2 a b).1, normal_d hg, normal_d hg, hg.1,
    Matrix.one_apply, dd_mul hf hf]
  ring

lemma inv_scaled (hg : NormalAt g x) (hf : f x ≠ 0) :
    (rescale g f x)⁻¹ = ((f x)^2)⁻¹ • (1 : Matrix Idx Idx ℝ) := by
  apply Matrix.inv_eq_left_inv
  simp [rescale, hg.1, smul_smul, hf]

lemma gamma_normal (hg : NormalAt g x) (i j k : Idx) :
    christoffel g x i j k = 0 := by
  simp [christoffel, normal_d hg]

lemma gamma_scaled (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (i j k : Idx) :
    christoffel (rescale g f) x i j k = f x *
      (d i f x * (if j = k then 1 else 0) + d j f x * (if i = k then 1 else 0) -
       d k f x * (if i = j then 1 else 0)) := by
  simp only [christoffel, scale_d hg hf]
  ring

/- Contracting the curvature tensor at a point with a scalar metric matrix. -/
lemma contract {B : Matrix Idx Idx ℝ} {c : ℝ} (hB : B = c • (1 : Matrix Idx Idx ℝ))
    (i : Idx) (F : Idx → ℝ) : (∑ k, B i k * F k) = c * F i := by
  simp [hB, Matrix.one_apply, mul_ite, ite_mul]

lemma scalar_diagonal {c : ℝ} (hB : (g x)⁻¹ = c • (1 : Matrix Idx Idx ℝ)) :
    scalar g x = c^2 * ∑ i, ∑ j, riemann g x i j i j := by
  unfold scalar
  simp_rw [contract hB]
  simp only [pow_two, Finset.mul_sum, mul_assoc]

lemma gamma_product (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x)
    (hn : f x ≠ 0) {i j : Idx} (hij : i ≠ j) (k : Idx) :
    ((f x)^2)⁻¹ *
      (christoffel (rescale g f) x i j k * christoffel (rescale g f) x j i k -
       christoffel (rescale g f) x i i k * christoffel (rescale g f) x j j k) =
      (if i = k then 2 * (d i f x)^2 + (d j f x)^2 else 0) +
      (if j = k then 2 * (d j f x)^2 + (d i f x)^2 else 0) - (d k f x)^2 := by
  simp only [gamma_scaled hg hf, if_neg hij, if_neg (Ne.symm hij), if_true]
  by_cases hik : i = k
  · subst k
    simp only [if_true, if_neg (Ne.symm hij)]
    field_simp
    ring
  by_cases hjk : j = k
  · subst k
    simp only [if_true, if_neg hij]
    field_simp
    ring
  simp only [if_neg hik, if_neg hjk]
  field_simp
  ring

lemma scaled_section (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x)
    (hn : f x ≠ 0) {i j : Idx} (hij : i ≠ j) :
    riemann (rescale g f) x i j i j =
    (f x)^2 * riemann g x i j i j -
      f x * (d i (d i f) x + d j (d j f) x) +
      2 * (d i f x)^2 + 2 * (d j f x)^2 - ∑ k, (d k f x)^2 := by
  unfold riemann
  simp_rw [contract (inv_scaled hg hn), gamma_product hg hf hn hij]
  simp only [scale_dd hg hf, if_neg hij, if_neg (Ne.symm hij), if_true,
    gamma_normal hg, mul_zero, sub_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  ring

lemma self_section (a : Coeff) (i : Idx) : riemann a x i i i i = 0 := by
  simp [riemann]

/- In dimension four the twelve ordered off-diagonal terms cancel every
gradient square, leaving six copies of each diagonal second derivative. -/
lemma four_trace (u : ℝ) (H V : Idx → ℝ) :
    (∑ i, ∑ j, if i = j then (0 : ℝ) else
      -u * (H i + H j) + 2 * V i + 2 * V j - ∑ k, V k) = -6 * u * ∑ i, H i := by
  simp [Fin.sum_univ_succ]
  ring

lemma section_sum (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (hn : f x ≠ 0) :
    (∑ i, ∑ j, riemann (rescale g f) x i j i j) =
    (f x)^2 * (∑ i, ∑ j, riemann g x i j i j) -
      6 * f x * ∑ i, d i (d i f) x := by
  have he (i j : Idx) :
      riemann (rescale g f) x i j i j = (f x)^2 * riemann g x i j i j +
      (if i = j then 0 else -f x * (d i (d i f) x + d j (d j f) x) +
        2 * (d i f x)^2 + 2 * (d j f x)^2 - ∑ k, (d k f x)^2) := by
    by_cases hij : i = j
    · subst j
      simp [self_section]
    rw [if_neg hij, scaled_section hg hf hn hij]
    ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [four_trace (f x) (fun i => d i (d i f) x) (fun i => (d i f x)^2)]
  simp only [← Finset.mul_sum]
  ring

lemma scalar_change (hg : NormalAt g x) (hf : ContDiffAt ℝ 2 f x) (hn : f x ≠ 0) :
    scalar (rescale g f) x * (f x)^3 =
      6 * (-(∑ i, d i (d i f) x)) + scalar g x * f x := by
  have hb : (g x)⁻¹ = (1 : ℝ) • (1 : Matrix Idx Idx ℝ) := by simp [hg.1]
  rw [scalar_diagonal (g := rescale g f) (x := x) (inv_scaled hg hn),
    scalar_diagonal (g := g) (x := x) hb, section_sum hg hf hn]
  field_simp
  ring

section Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M]

lemma field_center (φ : M → ℝ) (p : M) : field φ p (center p) = φ p := by
  unfold field center
  rw [(chartAt Space p).left_inv (mem_chart_source Space p)]

variable [IsManifold 𝓘(ℝ, Space) ∞ M]

lemma field_yamabe (g : Metric4 M) (φ : M → ℝ) (κ : ℝ) (p : M)
    (hg : NormalAt (metric g p) (center p)) (hf : ContDiffAt ℝ 2 (field φ p) (center p)) :
    euclideanEL g (-κ / 6) φ p = 0 ↔
      6 * lap φ p + curvature g p * φ p = κ * (φ p)^3 := by
  unfold euclideanEL lap curvature
  rw [euclidean hg hf, field_center]
  constructor <;> intro h <;> linarith only [h]

lemma yamabe_curvature (g : Metric4 M) (φ : M → ℝ) (κ : ℝ) (p : M)
    (hg : NormalAt (metric g p) (center p)) (hf : ContDiffAt ℝ 2 (field φ p) (center p))
    (hp : 0 < φ p) :
    6 * lap φ p + curvature g p * φ p = κ * (φ p)^3 ↔
      conformalCurvature g φ p = κ := by
  have hn : field φ p (center p) ≠ 0 := by rw [field_center]; exact hp.ne'
  have h := scalar_change hg hf hn
  rw [field_center] at h
  unfold lap curvature conformalCurvature
  rw [← h, mul_left_inj' (pow_ne_zero 3 hp.ne')]

end Manifold
end
end Yamabe4

theorem OMA.solution : type_of% @OMA.S_mo_238520_c2.main := by
  constructor
  · intro q f x hf
    exact Yamabe4.lorentz hf q
  intro M t c m g φ κ hg hf hp
  exact ⟨forall_congr' (fun p => Yamabe4.field_yamabe g φ κ p (hg p) (hf p)),
    forall_congr' (fun p => Yamabe4.yamabe_curvature g φ κ p (hg p) (hf p) (hp p))⟩
