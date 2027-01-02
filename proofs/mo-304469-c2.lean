import OMAStatements.S_mo_304469_c2
import Mathlib

open Set Filter Topology

namespace RicciIso

open OMA.S_mo_304469_c2

/-- Second derivative along a line. -/
theorem line_deriv2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e : E) :
    deriv (deriv fun s : ℝ => f (x + s • e)) 0 = iteratedFDeriv ℝ 2 f x ![e, e] ∧
      deriv (fun s : ℝ => f (x + s • e)) 0 = fderiv ℝ f x e := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f (x + s • e) e) s :=
    fun s => ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s (hl s)
  have h2 : deriv (fun s : ℝ => f (x + s • e)) = fun s => fderiv ℝ f (x + s • e) e :=
    funext fun s => (h1 s).deriv
  have hf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • e)) (fderiv ℝ (fderiv ℝ f) (x + (0:ℝ) • e) e) 0 :=
    (hf' _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h4 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • e) e)
      (fderiv ℝ (fderiv ℝ f) (x + (0:ℝ) • e) e e) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) e)
  constructor
  · rw [h2, h4.deriv, iteratedFDeriv_two_apply]
    simp
  · rw [(h1 0).deriv]; simp

/-- At a global maximum the Laplacian is not positive. -/
theorem laplacian_max {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (hx : ∀ y, f y ≤ f x) :
    Laplacian.laplacian f x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonpos fun i _ => ?_
  set e := stdOrthonormalBasis ℝ E i
  obtain ⟨h1, -⟩ := line_deriv2 hf x e
  rw [← h1]
  set g : ℝ → ℝ := fun s => f (x + s • e) with hg
  by_contra hpos
  push Not at hpos
  have hmax : IsLocalMax g 0 := Eventually.of_forall fun s => by simpa [hg] using hx _
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc.continuousAt
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax, hmin] with s a b using le_antisymm a b
  have : deriv (deriv g) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]; simp
  linarith

/-- A Euclidean motion and its linear part. -/
theorem motion (φ : E ≃ᵢ E) : ∃ L : E ≃ₗᵢ[ℝ] E, (∀ x v, φ (x + v) = φ x + L v) ∧
    ∀ x, HasFDerivAt φ (L.toContinuousLinearEquiv : E →L[ℝ] E) x := by
  let A := φ.toRealAffineIsometryEquiv
  have hA : ∀ x, A x = φ x := fun x => by simp [A]
  have h1 : ∀ x v, φ (x + v) = φ x + A.linearIsometryEquiv v := fun x v => by
    have := A.map_vadd x v
    rw [hA, hA] at this
    simpa [add_comm] using this
  refine ⟨A.linearIsometryEquiv, h1, fun x => ?_⟩
  have h2 : (φ : E → E) = fun y => φ 0 + A.linearIsometryEquiv y := funext fun y => by
    simpa using h1 0 y
  rw [h2]
  exact (A.linearIsometryEquiv.toContinuousLinearEquiv.hasFDerivAt).const_add _

/-- The Laplacian commutes with Euclidean motions. -/
theorem laplacian_motion {f : E → ℝ} (hf : ContDiff ℝ 2 f) (φ : E ≃ᵢ E) (hφ : ContDiff ℝ 2 φ) (x : E) :
    Laplacian.laplacian (fun y => f (φ y)) x = Laplacian.laplacian f (φ x) := by
  obtain ⟨L, hL, -⟩ := motion φ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      ((stdOrthonormalBasis ℝ E).map L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (line_deriv2 (f := fun y => f (φ y)) (hf.comp hφ) x _).1, ← (line_deriv2 hf (φ x) _).1]
  congr 2
  funext s
  simp [hL]

theorem motion_contDiff (φ : E ≃ᵢ E) : ContDiff ℝ 2 φ := by
  obtain ⟨L, hL, -⟩ := motion φ
  have h2 : (φ : E → E) = fun y => φ 0 + L y := funext fun y => by simpa using hL 0 y
  rw [h2]
  exact contDiff_const.add L.toContinuousLinearEquiv.contDiff

/-- Preserving the metric means preserving the conformal factor. -/
theorem preserves_iff (φ : E ≃ᵢ E) (u : E → ℝ) : PreservesMetric φ u ↔ ∀ x, u (φ x) = u x := by
  obtain ⟨L, -, hD⟩ := motion φ
  constructor
  · intro h x
    have := h x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [(hD x).fderiv] at this
    simp only [metric, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq] at this
    simpa using this
  · intro h x v w
    rw [(hD x).fderiv]
    simp [metric, h x]

/-- Equation for the conformal factor. -/
theorem factor_eq {T : ℝ} {f : ℝ → ℝ} {u : ℝ → E → ℝ} (h : IsFlow T f u) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : E) : HasDerivWithinAt (fun s => u s x)
      (Real.exp (-2 * u t x) * Laplacian.laplacian (u t) x + f t / 2) (Icc 0 T) t := by
  have h1 := h.2.2.2.2 t ht x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have h2 := (h1.log (by simp [metric])).div_const 2
  have e1 : (fun s => Real.log (metric (u s) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1)) / 2) = fun s => u s x := by
    funext s; simp [metric]
  rw [e1] at h2
  refine h2.congr_deriv ?_
  simp only [ricci, gauss]
  have : metric (u t) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ≠ 0 := by
    simp [metric]
  field_simp

/-- Every point of the plane is a lattice translate of a point of the compact unit square. -/
def Q : Set E := (WithLp.toLp 2) '' (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1)

theorem Q_compact : IsCompact Q :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem Q_cover (x : E) : ∃ k ∈ lattice, x + k ∈ Q := by
  refine ⟨WithLp.toLp 2 fun i => ((-⌊x i⌋ : ℤ) : ℝ), fun i => ⟨-⌊x i⌋, rfl⟩,
    fun i => Int.fract (x i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  ext i
  simp [Int.fract, sub_eq_add_neg]

/-- A left maximum has non-negative one-sided derivative. -/
theorem deriv_nonneg_left {T t d : ℝ} {h : ℝ → ℝ} (ht : t ∈ Icc 0 T) (h0 : 0 < t)
    (hd : HasDerivWithinAt h d (Icc 0 T) t) (hm : ∀ s ∈ Icc 0 T, h s ≤ h t) : 0 ≤ d := by
  have h1 : HasDerivWithinAt h d (Ico 0 t) t :=
    hd.mono fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have : (𝓝[Ico 0 t] t).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT h0]; infer_instance
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hm s ⟨hs.1, hs.2.le.trans ht.2⟩]) (by linarith [hs.2])

/-- Comparison of two solutions with the same function `f` and the same initial metric. -/
theorem compare {T : ℝ} {f : ℝ → ℝ} {u v : ℝ → E → ℝ} (hu : IsFlow T f u) (hv : IsFlow T f v)
    (h0 : ∀ x, u 0 x = v 0 x) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := by
  intro t₁ ht₁ x₁
  by_contra hlt
  push Not at hlt
  have hK : IsCompact (Icc 0 T ×ˢ Q) := isCompact_Icc.prod Q_compact
  have hsub : Icc 0 T ×ˢ Q ⊆ Icc 0 T ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hv.2.2.1.mono hsub)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hv.2.1.mono hsub)
  set L : ℝ := 2 * Real.exp (2 * B) * C + 1 with hL
  let h : ℝ × E → ℝ := fun p => Real.exp (-L * p.1) * (u p.1 p.2 - v p.1 p.2)
  have hcont : ContinuousOn h (Icc 0 T ×ˢ Q) :=
    (by fun_prop : Continuous fun p : ℝ × E => Real.exp (-L * p.1)).continuousOn.mul
      ((hu.2.1.mono hsub).sub (hv.2.1.mono hsub))
  obtain ⟨k₁, hk₁, hk₁Q⟩ := Q_cover x₁
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, hmax⟩ := hK.exists_isMaxOn ⟨(t₁, x₁ + k₁), ht₁, hk₁Q⟩ hcont
  have hall : ∀ s ∈ Icc 0 T, ∀ y, h (s, y) ≤ h (t, x) := by
    intro s hs y
    obtain ⟨k, hk, hkQ⟩ := Q_cover y
    have := hmax (show (s, y + k) ∈ Icc 0 T ×ˢ Q from ⟨hs, hkQ⟩)
    simpa [h, hu.2.2.2.1 s hs y k hk, hv.2.2.2.1 s hs y k hk] using this
  have hpos : 0 < h (t, x) := lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (sub_pos.2 hlt)) (hall t₁ ht₁ x₁)
  have hw : 0 < u t x - v t x := pos_of_mul_pos_right hpos (Real.exp_pos _).le
  have htpos : 0 < t := by
    change t ∈ Icc 0 T at ht
    rcases ht.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', h0 x, sub_self] at hw; exact absurd hw (lt_irrefl _)
  -- space: the Laplacian of the difference is not positive
  have hlap : Laplacian.laplacian (u t) x ≤ Laplacian.laplacian (v t) x := by
    have h1 := laplacian_max ((hu.1 t ht).sub (hv.1 t ht)) x fun y => by
      have := hall t ht y
      exact le_of_mul_le_mul_left this (Real.exp_pos _)
    have h2 := (hu.1 t ht).contDiffAt.laplacian_sub (hv.1 t ht).contDiffAt (x := x)
    have h3 : Laplacian.laplacian (fun y => u t y - v t y) x =
      Laplacian.laplacian (u t) x - Laplacian.laplacian (v t) x := h2
    linarith
  -- time: the derivative of the weighted difference is not negative
  have hexp : HasDerivWithinAt (fun s : ℝ => Real.exp (-L * s)) (Real.exp (-L * t) * (-L))
      (Icc 0 T) t := by
    have : HasDerivAt (fun s : ℝ => -L * s) (-L) t := by
      simpa using (hasDerivAt_id t).const_mul (-L)
    exact this.exp.hasDerivWithinAt
  have hd := deriv_nonneg_left ht htpos (hexp.mul ((factor_eq hu ht x).sub (factor_eq hv ht x)))
    fun s hs => hall s hs x
  set a := u t x
  set b := v t x
  set la := Laplacian.laplacian (u t) x
  set lb := Laplacian.laplacian (v t) x
  have hd' : L * (a - b) ≤ Real.exp (-2 * a) * la - Real.exp (-2 * b) * lb := by
    have : 0 ≤ Real.exp (-L * t) * ((Real.exp (-2 * a) * la - Real.exp (-2 * b) * lb) - L * (a - b)) := by
      refine hd.trans (le_of_eq ?_)
      simp only [Pi.sub_apply]
      ring
    have := nonneg_of_mul_nonneg_right this (Real.exp_pos _)
    linarith
  have hC' : |lb| ≤ C := hC (t, x) ⟨ht, hx⟩
  have hB' : |b| ≤ B := hB (t, x) ⟨ht, hx⟩
  have h1 : Real.exp (-2 * a) * la ≤ Real.exp (-2 * a) * lb :=
    mul_le_mul_of_nonneg_left hlap (Real.exp_pos _).le
  have h2 : Real.exp (-2 * a) = Real.exp (-2 * b) * Real.exp (-2 * (a - b)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : -2 * (a - b) + 1 ≤ Real.exp (-2 * (a - b)) := Real.add_one_le_exp _
  have h4 : Real.exp (-2 * (a - b)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : Real.exp (-2 * b) ≤ Real.exp (2 * B) :=
    Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le hB'])
  have h6 : (Real.exp (-2 * b) - Real.exp (-2 * a)) ≤ Real.exp (2 * B) * (2 * (a - b)) := by
    rw [h2]
    calc Real.exp (-2 * b) - Real.exp (-2 * b) * Real.exp (-2 * (a - b))
        = Real.exp (-2 * b) * (1 - Real.exp (-2 * (a - b))) := by ring
      _ ≤ Real.exp (2 * B) * (2 * (a - b)) :=
        mul_le_mul h5 (by linarith) (by linarith) (Real.exp_pos _).le
  have h7 : 0 ≤ Real.exp (-2 * b) - Real.exp (-2 * a) := by
    rw [h2]; nlinarith [Real.exp_pos (-2 * b)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC'
  have h8 : (Real.exp (-2 * b) - Real.exp (-2 * a)) * (-lb) ≤
      Real.exp (2 * B) * (2 * (a - b)) * C :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs lb).trans hC') h7).trans
      (mul_le_mul_of_nonneg_right h6 hC0)
  rw [hL] at hd'
  nlinarith

/-- Moving a solution by a lattice preserving Euclidean motion gives a solution with the same `f`. -/
theorem flow_motion {T : ℝ} {f : ℝ → ℝ} {u : ℝ → E → ℝ} (h : IsFlow T f u) (φ : E ≃ᵢ E)
    (hφ : ∀ x, ∀ k ∈ lattice, φ (x + k) - φ x ∈ lattice) : IsFlow T f fun t x => u t (φ x) := by
  have hc := motion_contDiff φ
  have hpc : Continuous fun p : ℝ × E => (p.1, φ p.2) :=
    continuous_fst.prodMk (φ.continuous.comp continuous_snd)
  have hlap : ∀ t ∈ Icc 0 T, ∀ x, Laplacian.laplacian (fun y => u t (φ y)) x =
      Laplacian.laplacian (u t) (φ x) := fun t ht x => laplacian_motion (h.1 t ht) φ hc x
  have hmaps : MapsTo (fun p : ℝ × E => (p.1, φ p.2)) (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨fun t ht => (h.1 t ht).comp hc, h.2.1.comp hpc.continuousOn hmaps, ?_, ?_, ?_⟩
  · exact (h.2.2.1.comp hpc.continuousOn hmaps).congr fun p hp => hlap p.1 hp.1 p.2
  · intro t ht x k hk
    have := h.2.2.2.1 t ht (φ x) _ (hφ x k hk)
    simpa using this
  · intro t ht x v w
    have := h.2.2.2.2 t ht (φ x) v w
    simpa only [ricci, gauss, metric, hlap t ht x] using this

theorem preserved {T : ℝ} {u : ℝ → E → ℝ} (φ : E ≃ᵢ E)
    (hφ : ∀ x, ∀ k ∈ lattice, φ (x + k) - φ x ∈ lattice) (h0 : PreservesMetric φ (u 0))
    (f : ℝ → ℝ) (h : IsFlow T f u) : ∀ t ∈ Icc 0 T, PreservesMetric φ (u t) := by
  rw [preserves_iff] at h0
  intro t ht
  rw [preserves_iff]
  intro x
  exact le_antisymm (compare (flow_motion h φ hφ) h h0 t ht x)
    (compare h (flow_motion h φ hφ) (fun x => (h0 x).symm) t ht x)

end RicciIso

theorem OMA.solution : type_of% @OMA.S_mo_304469_c2.main := by
  intro T u φ hφ h0
  exact ⟨RicciIso.preserved φ hφ h0, RicciIso.preserved φ hφ h0 _⟩
