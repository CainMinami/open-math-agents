import OMAStatements.S_mo_221884_c2

open OMA.S_mo_221884_c2 Filter Topology

private lemma curvature (f : Plane → ℝ) (p : Plane) (hf : ContDiffAt ℝ 2 f p) :
    gauss f p = (H f p u u * H f p v v - (H f p u v)^2) / (W f p)^2 := by
  have hw : 0 < W f p := by unfold W; positivity
  have metric : detForm (firstForm f p) = W f p := by
    simp [detForm, firstForm, W, u, v]
    <;> ring
  have sym : H f p v u = H f p u v :=
    (hf.isSymmSndFDerivAt (by simp)).eq v u
  rw [gauss, metric]
  unfold detForm secondForm
  rw [sym, div_mul_div_comm, div_mul_div_comm, ← sub_div, ← pow_two,
    Real.mul_self_sqrt hw.le]
  <;> field_simp
  <;> ring

private lemma invariant (f : Plane → ℝ) (hf : ContDiffAt ℝ 2 f 0)
    (R : Plane →L[ℝ] Plane) (he : f ∘ R =ᶠ[𝓝 0] f)
    (hd : ∀ᶠ x in 𝓝 (0 : Plane), DifferentiableAt ℝ f (R x))
    (x y : Plane) : H f 0 (R x) (R y) = H f 0 x y := by
  have h : (fun z => (fderiv ℝ f (R z)).comp R) =ᶠ[𝓝 0] fderiv ℝ f := by
    filter_upwards [hd, he.fderiv (𝕜 := ℝ)] with z hz hez
    rw [← hez, fderiv_comp z hz R.differentiableAt, R.hasFDerivAt.fderiv]
  have d := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have dr : HasFDerivAt (fderiv ℝ f) (H f 0) (R 0) := by rw [map_zero]; exact d
  have e := (((dr.comp 0 R.hasFDerivAt).clm_comp
    (hasFDerivAt_const R (0 : Plane) (𝕜 := ℝ))).congr_of_eventuallyEq h.symm).unique d
  simpa [H] using congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L x y) e

theorem OMA.solution : type_of% @OMA.S_mo_221884_c2.main := by
  intro a ha f U ho hf
  have smooth : ∀ p ∈ U, ContDiffAt ℝ 2 f p :=
    fun p hp => hf.contDiffAt (ho.mem_nhds hp)
  constructor
  · apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have hw : 0 < W f p := by unfold W; positivity
    rw [curvature f p (smooth p hp), div_eq_div_iff (by positivity) (by positivity)]
    unfold W
    constructor <;> intro h <;> linarith
  intro h0 R c s hcs hs hu hv hrot
  have he : f ∘ R =ᶠ[𝓝 0] f := by
    filter_upwards [ho.mem_nhds h0] with z hz using hrot z hz
  have hd : ∀ᶠ x in 𝓝 (0 : Plane), DifferentiableAt ℝ f (R x) := by
    filter_upwards [R.continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (show R 0 ∈ U by simpa using h0))] with x hx
    exact (smooth _ hx).differentiableAt (by norm_num)
  have inv := invariant f (smooth 0 h0) R he hd
  have h1 := inv u u
  have h2 := inv u v
  have sym : H f 0 v u = H f 0 u v :=
    ((smooth 0 h0).isSymmSndFDerivAt (by simp)).eq v u
  simp only [hu, hv, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, sym] at h1 h2
  have b : H f 0 u v = 0 := by
    apply mul_left_cancel₀ (show 2*s ≠ 0 by exact mul_ne_zero (by norm_num) hs)
    linear_combination c * h1 - s * h2 - (c * H f 0 u u + s * H f 0 u v) * hcs
  have eq : H f 0 v v = H f 0 u u := by
    apply mul_left_cancel₀ hs
    linear_combination s * h1 + c * h2 - (s * H f 0 v v + c * H f 0 u v) * hcs
  rw [curvature f 0 (smooth 0 h0), b, eq, ← pow_two, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact ne_of_gt (lt_of_lt_of_le (by exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
    (show 0 ≤ (H f 0 u u)^2 / (W f 0)^2 by positivity))
