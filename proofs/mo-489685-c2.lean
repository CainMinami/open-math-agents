import OMAStatements.S_mo_489685_c2

noncomputable section
open MeasureTheory Set Real
open scoped Distributions RealInnerProductSpace ContDiff
namespace OMA.S_mo_489685_c2

private def weight (n : ℕ) := (1 / (n : ℝ)^2) / π^2
private def coeff (i : Idx) : ℝ :=
  weight i.1 * (![3, 1, 1, -4, -4] : Fin 5 → ℝ) i.2

private def C (r : ℝ) : Factor :=
  ⟨fun x => cos (r*x), by fun_prop, fun x => abs_cos_le_one _⟩
private def S (r : ℝ) : Factor :=
  ⟨fun x => sin (r*x), by fun_prop, fun x => abs_sin_le_one _⟩

private def trig (i : Idx) : Factor :=
  let r := π * i.1
  ![C 0, C (2*r), S (2*r), C r, S r] i.2

private theorem summable_coeff : Summable (fun i => ‖coeff i‖) :=
  Summable.mul_norm (f := weight) (g := (![3, 1, 1, -4, -4] : Fin 5 → ℝ))
    (hasSum_zeta_two.summable.div_const (π^2)).norm ((hasSum_fintype _).summable)

private theorem fourierB (z : ℝ) (hz : |z| ≤ 1) :
    HasSum (fun n => weight n * cos (2 * π * n * z)) (z^2 - |z| + 6⁻¹) := by
  have h := (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (show |z| ∈ Icc (0 : ℝ) 1 from ⟨abs_nonneg _, hz⟩)).div_const (π^2)
  rw [Nat.mul_one, ← bernoulliFun, bernoulliFun_two, sq_abs] at h
  convert! h using 1
  · funext n
    have he : cos (2 * π * n * |z|) = cos (2 * π * n * z) := by
      rw [← abs_of_nonneg (show 0 ≤ 2 * π * (n : ℝ) by positivity), ← abs_mul, cos_abs,
        abs_of_nonneg (show 0 ≤ 2 * π * (n : ℝ) by positivity)]
    rw [he]
    unfold weight
    ring
  · norm_num [Nat.factorial]
    field_simp

private theorem distSeries (x y : ℝ) (h : |x-y| ≤ 1) :
    HasSum (fun i => coeff i * ((trig i).val x * (trig i).val y)) |x-y| := by
  have hs : Summable (fun i => coeff i * ((trig i).val x * (trig i).val y)) := by
    apply Summable.of_norm_bounded summable_coeff
    intro i
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀
      ((trig i).bound x) (norm_nonneg _) ((trig i).bound y))
  have hw : HasSum weight (1/6) := by
    convert! hasSum_zeta_two.div_const (π^2) using 1
    field_simp
  have hh := ((hw.mul_left 3).add (fourierB (x-y) h)).sub
    ((fourierB ((x-y)/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).mul_left 4)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have he : 3 * (1 / 6 : ℝ) + ((x-y)^2 - |x-y| + 6⁻¹) -
      4 * (((x-y)/2)^2 - |x-y| / 2 + 6⁻¹) = |x-y| := by ring
  rw [he] at hh
  suffices (∑' i, coeff i * ((trig i).val x * (trig i).val y)) = |x-y| from
    this ▸ hs.hasSum
  apply HasSum.unique _ hh
  apply hs.hasSum.prod_fiberwise
  intro n
  convert! hasSum_fintype (fun j : Fin 5 =>
    coeff (n,j) * ((trig (n,j)).val x * (trig (n,j)).val y)) using 1
  simp [Fin.sum_univ_succ, coeff, trig, C, S]
  rw [show 2 * π * n * (x-y) = 2 * (π * n) * x - 2 * (π * n) * y by ring,
    show 2 * π * n * ((x-y)/2) = π * n * x - π * n * y by ring, cos_sub, cos_sub]
  ring

private abbrev μ := volume.restrict (Ioo (0 : ℝ) 1)

private theorem mulBound (a : Factor) (f : H) (x : ℝ) :
    ‖a.val x * f x‖ ≤ ‖f x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (a.bound x)

private def act (a : Factor) (f : H) : H :=
  ((Lp.memLp f).mono (a.smooth.continuous.aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable) (Filter.Eventually.of_forall (mulBound a f))).toLp
      (fun x => a.val x * f x)

private theorem act_ae (a : Factor) (f : H) :
    ⇑(act a f) =ᵐ[μ] fun x => a.val x * f x :=
  MemLp.coeFn_toLp _

private theorem act_le (a : Factor) (f : H) : ‖act a f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [act_ae a f] with x hx
  rw [hx]
  exact mulBound a f x

private def mult (a : Factor) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    ({ toFun := act a
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [act_ae a (f+g), Lp.coeFn_add f g, Lp.coeFn_add (act a f) (act a g),
           act_ae a f, act_ae a g] with x h1 h2 h3 h4 h5
         simp only [h1, h2, h3, h4, h5, Pi.add_apply, mul_add]
       map_smul' := by
         intro c f
         change act a (c • f) = c • act a f
         apply Lp.ext
         filter_upwards [act_ae a (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (act a f),
           act_ae a f] with x h1 h2 h3 h4
         simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
         ring } : H →ₗ[ℝ] H) 1 (fun f => by rw [one_mul]; exact act_le a f)

private theorem mult_le (a : Factor) : ‖mult a‖ ≤ 1 :=
  (mult a).opNorm_le_bound zero_le_one (fun f => by rw [one_mul]; exact act_le a f)

private theorem vec_ae (u : D) : ⇑(vec u) =ᵐ[μ] ⇑u := MemLp.coeFn_toLp _

private theorem mult_vec (a : Factor) (u : D) : mult a (vec u) = vec (cut a u) := by
  change act a (vec u) = _
  apply Lp.ext
  filter_upwards [act_ae a (vec u), vec_ae u, vec_ae (cut a u)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

open ContinuousLinearMap

private def term (K : H →L[ℝ] H) (i : Idx) : H →L[ℝ] H :=
  coeff i • (adjoint (mult (trig i))).comp (K.comp (mult (trig i)))

private theorem conv (K : H →L[ℝ] H) : Summable (term K) := by
  apply Summable.of_norm_bounded (summable_coeff.mul_right ‖K‖)
  intro i
  unfold term
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (opNorm_comp_le _ _).trans ?_
  rw [adjoint.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mult_le _)).trans ?_
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mult_le _))

end OMA.S_mo_489685_c2
open OMA.S_mo_489685_c2

theorem OMA.solution : type_of% @OMA.S_mo_489685_c2.main := by
  refine ⟨coeff, trig, trig, summable_coeff, ?_, ?_⟩
  · intro x hx y hy
    exact distSeries x y (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
  intro K k hk
  refine ⟨∑' i, term K i, ?_⟩
  intro u v
  have h := (innerSL ℝ (vec v)).hasSum
    ((ContinuousLinearMap.apply ℝ H (vec u)).hasSum (conv K).hasSum)
  rw [real_inner_comm]
  convert! h using 1
  funext i
  rw [hk]
  change _ = ⟪vec v, term K i (vec u)⟫
  rw [term, smul_apply, real_inner_smul_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, mult_vec, mult_vec, real_inner_comm]
