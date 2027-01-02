import OMAStatements.S_mo_446067_c2
import Mathlib

namespace OMA.P_mo_446067_c2

open OMA.S_mo_446067_c2
open scoped Manifold ContDiff Topology Bundle
open Bundle

universe u v

section Calculus

open MeasureTheory

theorem paramSmooth {n : ℕ} (m : ℕ) : ∀ {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (G : EuclideanSpace ℝ (Fin n) × ℝ → A), ContDiff ℝ ∞ G →
    ContDiff ℝ m (fun z ↦ ∫ s in (0 : ℝ)..1, G (z, s)) := by
  have key : ∀ {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
      (G : EuclideanSpace ℝ (Fin n) × ℝ → A), ContDiff ℝ ∞ G → ∀ z,
      HasFDerivAt (fun z ↦ ∫ s in (0 : ℝ)..1, G (z, s))
        (∫ s in (0 : ℝ)..1, (fderiv ℝ G (z, s)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) z := by
    intro A _ _ _ G hG z
    have hG' : Continuous (fun q ↦ (fderiv ℝ G q).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) :=
      (hG.continuous_fderiv (by simp)).clm_comp continuous_const
    obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hG'.continuousOn
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z s ↦ G (z, s))
      (F' := fun z s ↦ (fderiv ℝ G (z, s)).comp (ContinuousLinearMap.inl ℝ _ ℝ))
      (bound := fun _ ↦ C) (Metric.ball_mem_nhds z one_pos) ?_ ?_ ?_ ?_ ?_ ?_)
    · exact Filter.Eventually.of_forall fun y ↦
        (hG.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (y, s))).aestronglyMeasurable
    · exact (hG.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (z, s))).intervalIntegrable _ _
    · exact (hG'.comp (by fun_prop : Continuous fun s : ℝ ↦ (z, s))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s hs y hy ↦ hC (y, s) ⟨Metric.ball_subset_closedBall hy, ?_⟩
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact ⟨hs.1.le, hs.2⟩
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun s hs y hy ↦ ?_
      have h1 : HasFDerivAt G (fderiv ℝ G (y, s)) (y, s) :=
        (hG.differentiable (by simp) (y, s)).hasFDerivAt
      exact h1.comp y (hasFDerivAt_prodMk_left y s)
  induction m with
  | zero =>
    intro A _ _ _ G hG
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z ↦ (key G hG z).continuousAt)
  | succ m ih =>
    intro A _ _ _ G hG
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun z ↦ (key G hG z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z ↦ ∫ s in (0 : ℝ)..1, G (z, s)) = _ from funext fun z ↦ (key G hG z).fderiv]
    exact ih (fun q ↦ (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ _ ℝ))
      ((hG.fderiv_right (by simp)).clm_comp contDiff_const)

theorem hadamardE {n : ℕ} {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (g : EuclideanSpace ℝ (Fin n) → A) (p : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (hg : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ g z) :
    ∃ h : EuclideanSpace ℝ (Fin n) → A, (∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ h z) ∧
      ∀ᶠ z in 𝓝 p, g z = g (z - (z k - p k) • EuclideanSpace.single k 1) + (z k - p k) • h z := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hg
  let χ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hG : ContDiff ℝ ∞ (fun z ↦ χ z • g z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · refine χ.contDiffAt.smul (hr' z ?_)
      rw [χ.tsupport_eq] at hz
      have h2 : dist z p ≤ r / 2 := hz
      exact Metric.mem_ball.2 (by linarith)
    · refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  set G := fun z ↦ χ z • g z with hGdef
  let c : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun q ↦
    q.1 - ((1 - q.2) * (q.1 k - p k)) • EuclideanSpace.single k 1
  have hc : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ q.1 k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst
    exact contDiff_fst.sub (((contDiff_const.sub contDiff_snd).mul
      (h1.sub contDiff_const)).smul contDiff_const)
  have hH : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ G (c q) (EuclideanSpace.single k 1)) :=
    ((hG.fderiv_right (by simp)).comp hc).clm_apply contDiff_const
  refine ⟨fun z ↦ ∫ s in (0 : ℝ)..1, fderiv ℝ G (c (z, s)) (EuclideanSpace.single k 1), ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z ↦
      (contDiff_infty.2 fun m ↦ paramSmooth m _ hH).contDiffAt
  · have hev : ∀ᶠ z in 𝓝 p, G z = g z := by
      filter_upwards [χ.eventuallyEq_one] with z hz
      change χ z • g z = g z
      rw [hz]; exact one_smul _ _
    have hcont : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦
        z - (z k - p k) • EuclideanSpace.single k (1 : ℝ)) (𝓝 p) (𝓝 p) := by
      have : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        z - (z k - p k) • EuclideanSpace.single k (1 : ℝ)) := by fun_prop
      simpa using this.tendsto p
    filter_upwards [hev, hcont.eventually hev] with z h1 h2
    rw [← h1, ← h2]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ G (c (z, s)))
        ((z k - p k) • fderiv ℝ G (c (z, s)) (EuclideanSpace.single k 1)) s := by
      intro s _
      have h3 : HasDerivAt (fun s ↦ c (z, s)) ((z k - p k) • EuclideanSpace.single k (1:ℝ)) s := by
        have h4 : HasDerivAt (fun s : ℝ ↦ (1 - s) * (z k - p k)) (-(z k - p k)) s := by
          simpa using ((hasDerivAt_id s).const_sub 1).mul_const (z k - p k)
        have h7 := (h4.smul_const (EuclideanSpace.single k (1:ℝ))).const_sub z
        rw [neg_smul, neg_neg] at h7
        exact h7
      have h5 := (hG.differentiable (by simp) (c (z, s))).hasFDerivAt.comp_hasDerivAt s h3
      rw [map_smul] at h5
      exact h5
    have hi : Continuous (fun s : ℝ ↦
        (z k - p k) • fderiv ℝ G (c (z, s)) (EuclideanSpace.single k 1)) :=
      (hH.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (z, s))).const_smul (z k - p k)
    have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul] at h6
    rw [h6]
    simp [c]

/-- The coordinate subspace through `p` on which the first `k` coordinates agree with `p`. -/
def flat {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, i.val < k → z i = p i}

theorem flat_proj {n : ℕ} {p z : EuclideanSpace ℝ (Fin n)} {k : Fin n} (hz : z ∈ flat p k) :
    z - (z k - p k) • EuclideanSpace.single k 1 ∈ flat p (k + 1) := by
  intro i hi
  by_cases h : i = k
  · subst h; simp
  · have : i.val < k.val := by
      have : i.val ≠ k.val := fun h' ↦ h (Fin.ext h')
      omega
    simp [h, hz i this]

theorem densityE {n : ℕ} {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (g : EuclideanSpace ℝ (Fin n) → A) (p : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (hg : ∀ᶠ z in 𝓝 p, ContinuousAt g z)
    (h : ∀ᶠ z in 𝓝 p, z ∈ flat p k → (z k - p k) • g z = 0) :
    ∀ᶠ z in 𝓝 p, z ∈ flat p k → g z = 0 := by
  filter_upwards [hg, h.eventually_nhds] with z hz hz' hzf
  by_cases hk : z k - p k = 0
  · let c : ℝ → EuclideanSpace ℝ (Fin n) := fun ε ↦ z + ε • EuclideanSpace.single k 1
    have hc : Filter.Tendsto c (𝓝[≠] 0) (𝓝 z) := by
      have : Continuous c := by fun_prop
      have h0 := this.tendsto 0
      simp only [c, zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h1 : Filter.Tendsto (g ∘ c) (𝓝[≠] 0) (𝓝 (g z)) := hz.tendsto.comp hc
    have h2 : (g ∘ c) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
      filter_upwards [hc.eventually hz', self_mem_nhdsWithin] with ε h3 h4
      have h5 : c ε ∈ flat p k := by
        intro i hi
        have : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hi
        simp [c, this, hzf i hi]
      have h6 : c ε k - p k = ε := by
        simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
          smul_eq_mul, mul_one]
        linarith
      have h7 := h3 h5
      rw [h6] at h7
      exact (smul_eq_zero.1 h7).resolve_left h4
    exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  · exact (smul_eq_zero.1 (hz'.self_of_nhds hzf)).resolve_left hk

end Calculus

section Local

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Smoothness near `x` of a map into a normed space. -/
def Sm (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (x : M) (g : M → A) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, A) ∞ g y

theorem Sm.congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {x : M} {g h : M → A}
    (hg : Sm n x g) (H : ∀ᶠ y in 𝓝 x, h y = g y) : Sm n x h := by
  filter_upwards [hg, H.eventually_nhds] with y h1 h2 using h1.congr_of_eventuallyEq h2

theorem Sm.clm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {x : M} (T : M → A →L[ℝ] B)
    (h : ∀ c, Sm n x (fun y ↦ T y c)) : Sm n x T := by
  classical
  let b := Module.finBasis ℝ A
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt (𝓡 n) 𝓘(ℝ, B) ∞ (fun y ↦ T y (b i)) y :=
    Filter.eventually_all.2 fun i ↦ h (b i)
  have h2 : T = fun y ↦ ∑ i, ContinuousLinearMap.smulRightL ℝ A B
      (LinearMap.toContinuousLinearMap (b.coord i)) (T y (b i)) := by
    funext y
    ext a
    conv_lhs => rw [← b.sum_repr a, map_sum]
    simp
  rw [h2]
  filter_upwards [h1] with y hy
  exact contMDiffAt_finsetSum fun i _ ↦
    (ContinuousLinearMap.contDiff _).contDiffAt.comp_contMDiffAt (hy i)

theorem exists_genInv {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (b : A →ₗ[ℝ] B) : ∃ t : B →ₗ[ℝ] A, ∀ v, b (t (b v)) = b v := by
  obtain ⟨r, hr⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨t, ht⟩ := r.exists_extend
  refine ⟨t, fun v ↦ ?_⟩
  have h1 : t (b v) = r (b.rangeRestrict v) := LinearMap.congr_fun ht (b.rangeRestrict v)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (b.rangeRestrict v))

/-- Exactness at the fibre over `x` gives exactness on germs of smooth maps. -/
theorem localExact {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {x : M}
    (a : M → A →L[ℝ] B) (b : M → B →L[ℝ] C) (ha : Sm n x a) (hb : Sm n x b)
    (hba : ∀ᶠ y in 𝓝 x, ∀ v, b y (a y v) = 0)
    (hx : ∀ v, b x v = 0 → ∃ w, a x w = v) (g : M → B) (hg : Sm n x g)
    (hbg : ∀ᶠ y in 𝓝 x, b y (g y) = 0) :
    ∃ w : M → A, Sm n x w ∧ ∀ᶠ y in 𝓝 x, g y = a y (w y) := by
  have : CompleteSpace B := FiniteDimensional.complete ℝ B
  obtain ⟨t₀, ht₀⟩ := exists_genInv (b x).toLinearMap
  obtain ⟨r₀, hr₀⟩ := exists_genInv (a x).toLinearMap
  let t : C →L[ℝ] B := LinearMap.toContinuousLinearMap t₀
  let r : B →L[ℝ] A := LinearMap.toContinuousLinearMap r₀
  let s : B →L[ℝ] A := r.comp (ContinuousLinearMap.id ℝ B - t.comp (b x))
  let Q : M → B →L[ℝ] B := fun y ↦ (a y).comp s + t.comp (b y)
  have hQx : Q x = 1 := by
    ext v
    have h1 : b x (v - t (b x v)) = 0 := by
      rw [map_sub, show b x (t (b x v)) = b x v from ht₀ v, sub_self]
    obtain ⟨w, hw⟩ := hx _ h1
    change a x (r (v - t (b x v))) + t (b x v) = v
    rw [← hw, show a x (r (a x w)) = a x w from hr₀ w, hw, sub_add_cancel]
  have hQs : Sm n x Q := by
    filter_upwards [ha, hb] with y h1 h2
    exact (h1.clm_comp contMDiffAt_const).add (contMDiffAt_const.clm_comp h2)
  have hQc : ContinuousAt Q x := hQs.self_of_nhds.continuousAt
  have hU : ∀ᶠ y in 𝓝 x, IsUnit (Q y) := by
    refine hQc.eventually (p := fun T ↦ IsUnit T) (Units.isOpen.mem_nhds ?_)
    rw [hQx]; exact isUnit_one
  refine ⟨fun y ↦ s (Ring.inverse (Q y) (g y)), ?_, ?_⟩
  · filter_upwards [hQs, hU, hg] with y h1 h2 h3
    obtain ⟨q, hq⟩ := h2
    have h4 : ContDiffAt ℝ ∞ Ring.inverse (Q y) := hq ▸ contDiffAt_ringInverse ℝ q
    have h5 := (h4.comp_contMDiffAt h1).clm_apply h3
    exact s.contDiff.contDiffAt.comp_contMDiffAt h5
  · filter_upwards [hba, hbg, hU] with y h1 h2 h3
    have h4 : ∀ v, Q y (Ring.inverse (Q y) v) = v := fun v ↦ by
      have := Ring.mul_inverse_cancel _ h3
      exact DFunLike.congr_fun this v
    have h5 : ∀ v, Ring.inverse (Q y) (Q y v) = v := fun v ↦ by
      have := Ring.inverse_mul_cancel _ h3
      exact DFunLike.congr_fun this v
    have h6 : ∀ v, b y v = 0 → Q y v = a y (s v) := fun v hv ↦ by
      change a y (s v) + t (b y v) = _
      rw [hv, map_zero, add_zero]
    let K := LinearMap.ker (b y).toLinearMap
    let q : K →ₗ[ℝ] K := (Q y).toLinearMap.restrict (p := K) (q := K) (fun v hv ↦ by
      change b y (Q y v) = 0
      rw [h6 v hv, h1])
    have hqi : Function.Injective q := fun v w hvw ↦ by
      have : Q y v.1 = Q y w.1 := congrArg Subtype.val hvw
      exact Subtype.ext (by rw [← h5 v.1, this, h5])
    obtain ⟨p, hp⟩ := LinearMap.injective_iff_surjective.1 hqi ⟨g y, h2⟩
    have hp' : Q y p.1 = g y := congrArg Subtype.val hp
    rw [← hp', h5, h6 _ p.2]

/-! Transport of sections to functions. -/

variable (V : SmoothBundle.{u, v} n M) (x : M)

/-- The local trivialization near `x` on the fibre at `y`. -/
noncomputable def toF (y : M) : V.E y →L[ℝ] V.F :=
  (trivializationAt V.F V.E x).continuousLinearMapAt ℝ y

/-- The inverse of the local trivialization near `x` on the fibre at `y`. -/
noncomputable def ofF (y : M) : V.F →L[ℝ] V.E y :=
  (trivializationAt V.F V.E x).symmL ℝ y

theorem base_near : ∀ᶠ y in 𝓝 x, y ∈ (trivializationAt V.F V.E x).baseSet :=
  (trivializationAt V.F V.E x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt V.F V.E x)

theorem ofF_toF : ∀ᶠ y in 𝓝 x, ∀ a, ofF V x y (toF V x y a) = a := by
  filter_upwards [base_near V x] with y hy a
  exact (trivializationAt V.F V.E x).symmL_continuousLinearMapAt hy a

theorem toF_ofF : ∀ᶠ y in 𝓝 x, ∀ a, toF V x y (ofF V x y a) = a := by
  filter_upwards [base_near V x] with y hy a
  exact (trivializationAt V.F V.E x).continuousLinearMapAt_symmL hy a

variable {V x}

theorem sm_iff (s : ∀ y, V.E y) : s ∈ sectionsNear V x ↔ Sm n x (fun y ↦ toF V x y (s y)) := by
  have key : ∀ᶠ y in 𝓝 x, (ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V.F)) ∞
      (fun z ↦ TotalSpace.mk' V.F z (s z)) y ↔
      ContMDiffAt (𝓡 n) 𝓘(ℝ, V.F) ∞ (fun y ↦ toF V x y (s y)) y) := by
    filter_upwards [(base_near V x).eventually_nhds] with y hy
    rw [(trivializationAt V.F V.E x).contMDiffAt_section_iff hy.self_of_nhds]
    refine Filter.EventuallyEq.contMDiffAt_iff ?_
    filter_upwards [hy] with z hz
    exact ((trivializationAt V.F V.E x).continuousLinearMapAt_apply_of_mem (R := ℝ) (hb := hz) _).symm
  exact Filter.eventually_congr key

theorem ofF_smooth {g : M → V.F} (hg : Sm n x g) : (fun y ↦ ofF V x y (g y)) ∈ sectionsNear V x := by
  rw [sm_iff]
  exact hg.congr ((toF_ofF V x).mono fun y h ↦ h _)

theorem app_smooth {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) {s : ∀ y, V.E y}
    (hs : s ∈ sectionsNear V x) : (fun y ↦ φ.app y (s y)) ∈ sectionsNear W x :=
  (φ.onSections x ⟨s, hs⟩).2

/-- A bundle map written in the local trivializations near `x`. -/
noncomputable def loc {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) (x y : M) :
    V.F →L[ℝ] W.F :=
  LinearMap.toContinuousLinearMap
    ((toF W x y).toLinearMap ∘ₗ φ.app y ∘ₗ (ofF V x y).toLinearMap)

theorem loc_apply {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) (x y : M) (a : V.F) :
    loc φ x y a = toF W x y (φ.app y (ofF V x y a)) := rfl

theorem loc_smooth {V W : SmoothBundle.{u, v} n M} (φ : BundleHom V W) (x : M) (a : V.F) :
    Sm n x (fun y ↦ loc φ x y a) :=
  (sm_iff _).1 (app_smooth φ (ofF_smooth (Filter.Eventually.of_forall fun _ ↦ contMDiffAt_const)))

/-! Coordinates. -/

/-- The points near `x` at which the first `k` coordinates agree with those of `x`. -/
def Fl (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (x : M) (k : ℕ) : Set M :=
  {y | extChartAt (𝓡 n) x y ∈ flat (extChartAt (𝓡 n) x x) k}

/-- The coordinate number `k`, centred at `x`. -/
noncomputable def tau (x : M) (k : Fin n) (y : M) : ℝ :=
  extChartAt (𝓡 n) x y k - extChartAt (𝓡 n) x x k

theorem Fl_symm {x : M} {k : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (h : extChartAt (𝓡 n) x ((extChartAt (𝓡 n) x).symm z) = z)
    (hz : z ∈ flat (extChartAt (𝓡 n) x x) k) : (extChartAt (𝓡 n) x).symm z ∈ Fl n x k := by
  have h' := h.symm ▸ hz
  exact h'

theorem toF_eq {x a y : M} (s : ∀ y, V.E y) (h : a = y) :
    toF V x a (s a) = toF V x y (s y) := by
  subst h; rfl

theorem chart_tendsto (x : M) :
    Filter.Tendsto (extChartAt (𝓡 n) x) (𝓝 x) (𝓝 (extChartAt (𝓡 n) x x)) :=
  (continuousAt_extChartAt x).tendsto

theorem chart_symm_tendsto (x : M) :
    Filter.Tendsto (extChartAt (𝓡 n) x).symm (𝓝 (extChartAt (𝓡 n) x x)) (𝓝 x) := by
  have h := (continuousAt_extChartAt_symm (I := 𝓡 n) x).tendsto
  rwa [extChartAt_to_inv] at h

theorem chart_left (x : M) : ∀ᶠ y in 𝓝 x, (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x y) = y := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x] with y hy
  exact (extChartAt (𝓡 n) x).left_inv hy

theorem chart_right (x : M) : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) x x),
    extChartAt (𝓡 n) x ((extChartAt (𝓡 n) x).symm z) = z := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 n) x] with y hy
  exact (extChartAt (𝓡 n) x).right_inv hy

variable [IsManifold (𝓡 n) ∞ M]

theorem chart_smooth (x : M) : Sm n x (extChartAt (𝓡 n) x) := by
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x)]
    with y hy
  exact contMDiffAt_extChartAt' hy

theorem chart_symm_smooth (x : M) : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) x x),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) x).symm z := by
  filter_upwards [(extChartAt_target_mem_nhds (I := 𝓡 n) x)|> eventually_mem_nhds_iff.2] with z hz
  exact (contMDiffOn_extChartAt_symm x).contMDiffAt hz

theorem tau_smooth (x : M) (k : Fin n) : Sm n x (tau (n := n) x k) := by
  filter_upwards [chart_smooth (n := n) x] with y hy
  exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contMDiffAt hy).sub contMDiffAt_const

theorem pull_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : M → A}
    (hg : Sm n x g) : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) x x),
      ContDiffAt ℝ ∞ (g ∘ (extChartAt (𝓡 n) x).symm) z := by
  filter_upwards [chart_symm_smooth x, (chart_symm_tendsto x).eventually hg] with z h1 h2
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp z h1)

/-- A section that vanishes where the first `k + 1` coordinates do is, where the first `k`
coordinates vanish, the coordinate number `k` times a smooth section. -/
theorem hadamardS (k : Fin n) {s : ∀ y, V.E y} (hs : s ∈ sectionsNear V x)
    (h0 : ∀ᶠ y in 𝓝 x, y ∈ Fl n x (k + 1) → s y = 0) :
    ∃ h ∈ sectionsNear V x, ∀ᶠ y in 𝓝 x, y ∈ Fl n x k → s y = tau x k y • h y := by
  have : CompleteSpace V.F := FiniteDimensional.complete ℝ V.F
  obtain ⟨h, h1, h2⟩ := hadamardE _ _ k (pull_smooth ((sm_iff s).1 hs))
  have h3 : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) x x), z ∈ flat (extChartAt (𝓡 n) x x) (k + 1) →
      ((fun y ↦ toF V x y (s y)) ∘ (extChartAt (𝓡 n) x).symm) z = 0 := by
    filter_upwards [chart_right x, (chart_symm_tendsto x).eventually h0] with z h4 h5 h6
    change toF V x _ (s _) = 0
    rw [h5 (Fl_symm h4 h6), map_zero]
  have hcont : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦
      z - (z k - extChartAt (𝓡 n) x x k) • EuclideanSpace.single k (1 : ℝ))
      (𝓝 (extChartAt (𝓡 n) x x)) (𝓝 (extChartAt (𝓡 n) x x)) := by
    have : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
      z - (z k - extChartAt (𝓡 n) x x k) • EuclideanSpace.single k (1 : ℝ)) := by fun_prop
    simpa using this.tendsto (extChartAt (𝓡 n) x x)
  refine ⟨fun y ↦ ofF V x y (h (extChartAt (𝓡 n) x y)), ofF_smooth ?_, ?_⟩
  · filter_upwards [chart_smooth (n := n) x, (chart_tendsto x).eventually h1] with y h4 h5
    exact h5.comp_contMDiffAt h4
  · filter_upwards [(chart_tendsto x).eventually h2,
      (chart_tendsto x).eventually (hcont.eventually h3), chart_left (n := n) x, ofF_toF V x]
      with y h4 h5 h6 h7 h8
    rw [h5 (flat_proj h8), zero_add] at h4
    simp only [Function.comp] at h4
    rw [toF_eq s h6] at h4
    rw [← h7 (s y), h4, map_smul]
    rfl

theorem densityS (k : Fin n) {s : ∀ y, V.E y} (hs : s ∈ sectionsNear V x)
    (h0 : ∀ᶠ y in 𝓝 x, y ∈ Fl n x k → tau x k y • s y = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ Fl n x k → s y = 0 := by
  have h1 := densityE ((fun y ↦ toF V x y (s y)) ∘ (extChartAt (𝓡 n) x).symm)
    (extChartAt (𝓡 n) x x) k ((pull_smooth ((sm_iff s).1 hs)).mono fun z h ↦ h.continuousAt) (by
      filter_upwards [chart_right x, (chart_symm_tendsto x).eventually h0] with z h4 h5 h6
      have h7 := h5 (Fl_symm h4 h6)
      have h8 := congrArg (toF V x _) h7
      rw [map_smul, map_zero, tau, h4] at h8
      exact h8)
  filter_upwards [(chart_tendsto x).eventually h1, chart_left (n := n) x, ofF_toF V x]
    with y h4 h6 h7 h8
  have h9 := h4 h8
  simp only [Function.comp] at h9
  rw [toF_eq s h6] at h9
  rw [← h7 (s y), h9, map_zero]

end Local

section Cone

/-- A map of cochain complexes of modules induces isomorphisms on all cohomology modules if and
only if its mapping cone is exact. -/
theorem cohAll_iff {R : Type*} [CommRing R] {A B : ℤ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (A i)] [∀ i, Module R (B i)]
    (d : ∀ i, A i →ₗ[R] A (i + 1)) (e : ∀ i, B i →ₗ[R] B (i + 1)) (f : ∀ i, A i →ₗ[R] B i)
    (h : ∀ i v, f (i + 1) (d i v) = e i (f i v)) :
    (∀ i, Function.Bijective (cohMap (f i) (f (i + 1)) (f (i + 1 + 1)) (h i) (h (i + 1)))) ↔
    ∀ j (v : A (j + 1 + 1)) (w : B (j + 1)), d (j + 1 + 1) v = 0 →
      f (j + 1 + 1) v + e (j + 1) w = 0 →
      ∃ (v' : A (j + 1)) (w' : B j), v = - d (j + 1) v' ∧ w = f (j + 1) v' + e j w' := by
  constructor
  · intro H j v w hv hw
    obtain ⟨p, hp⟩ : ∃ p, d (j + 1) p = v := by
      have h1 := (injective_iff_map_eq_zero _).1 (H (j + 1)).1
        (Submodule.Quotient.mk ⟨v, hv⟩) ((Submodule.Quotient.mk_eq_zero _).2
          ⟨-w, by
            change e (j + 1) (-w) = f (j + 1 + 1) v
            rw [map_neg, eq_comm, eq_neg_iff_add_eq_zero, hw]⟩)
      obtain ⟨p, hp⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
      exact ⟨p, hp⟩
    have h2 : e (j + 1) (f (j + 1) p + w) = 0 := by rw [map_add, ← h, hp, hw]
    obtain ⟨q', hq'⟩ := (H j).2 (Submodule.Quotient.mk ⟨_, h2⟩)
    obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    obtain ⟨r, hr⟩ := (Submodule.Quotient.eq _).1 hq'
    have hr' : e j r = f (j + 1) q - (f (j + 1) p + w) := hr
    have hq0 : d (j + 1) q = 0 := hq
    refine ⟨q - p, -r, ?_, ?_⟩
    · rw [map_sub, hq0, hp]; abel
    · rw [map_sub, map_neg, hr']; abel
  · intro H i
    constructor
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
      rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have hr' : e (j + 1) r = f (j + 1 + 1) v := hr
      obtain ⟨v', w', h1, -⟩ := H j v (-r) hv (by rw [map_neg, hr', add_neg_cancel])
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-v', ?_⟩
      change d (j + 1) (-v') = v
      rw [map_neg, h1]
    · intro a
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      have hw' : e (i + 1) w = 0 := hw
      obtain ⟨v', w', h1, h2⟩ := H i 0 w (map_zero _) (by rw [map_zero, hw', zero_add])
      refine ⟨Submodule.Quotient.mk ⟨v', neg_eq_zero.1 h1.symm⟩, ?_⟩
      refine (Submodule.Quotient.eq _).2 ⟨-w', ?_⟩
      change e i (-w') = f (i + 1) v' - w
      rw [h2, map_neg]; abel

end Cone

section Both

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {V W : BundleComplex.{u, v} n M}

/-- Exactness of the mapping cone on the fibres at `x`. -/
def FibEx (f : ComplexHom V W) (x : M) : Prop :=
  ∀ j (v : (V.X (j + 1 + 1)).E x) (w : (W.X (j + 1)).E x), (V.d (j + 1 + 1)).app x v = 0 →
      (f.f (j + 1 + 1)).app x v + (W.d (j + 1)).app x w = 0 →
      ∃ (v' : (V.X (j + 1)).E x) (w' : (W.X j).E x), v = - (V.d (j + 1)).app x v' ∧
        w = (f.f (j + 1)).app x v' + (W.d j).app x w'

/-- Exactness of the mapping cone, near `x`, on the smooth sections over the set `S`. -/
def SecEx (f : ComplexHom V W) (x : M) (S : Set M) : Prop :=
  ∀ j, ∀ v ∈ sectionsNear (V.X (j + 1 + 1)) x, ∀ w ∈ sectionsNear (W.X (j + 1)) x,
    (∀ᶠ y in 𝓝 x, y ∈ S → (V.d (j + 1 + 1)).app y (v y) = 0 ∧
      (f.f (j + 1 + 1)).app y (v y) + (W.d (j + 1)).app y (w y) = 0) →
    ∃ v' ∈ sectionsNear (V.X (j + 1)) x, ∃ w' ∈ sectionsNear (W.X j) x,
      ∀ᶠ y in 𝓝 x, y ∈ S → v y = - (V.d (j + 1)).app y (v' y) ∧
        w y = (f.f (j + 1)).app y (v' y) + (W.d j).app y (w' y)

theorem fib_iff (f : ComplexHom V W) (x : M) :
    (∀ i, Function.Bijective (fibreCohMap f i x)) ↔ FibEx f x :=
  cohAll_iff (fun i ↦ (V.d i).app x) (fun i ↦ (W.d i).app x) (fun i ↦ (f.f i).app x)
    (fun i ↦ f.comm i x)

theorem mk_eq {V : SmoothBundle.{u, v} n M} {x : M} (s t : sectionsNear V x) :
    (Submodule.Quotient.mk s : Stalk V x) = Submodule.Quotient.mk t ↔
      ∀ᶠ y in 𝓝 x, s.1 y = t.1 y := by
  rw [Submodule.Quotient.eq]
  change (∀ᶠ y in 𝓝 x, s.1 y - t.1 y = 0) ↔ _
  simp only [sub_eq_zero]

theorem stalk_iff (f : ComplexHom V W) (x : M) :
    (∀ i, Function.Bijective (stalkCohMap f i x)) ↔ SecEx f x Set.univ := by
  have h0 := cohAll_iff (R := smoothNear n x) (A := fun i ↦ Stalk (V.X i) x)
    (B := fun i ↦ Stalk (W.X i) x)
    (fun i ↦ (V.d i).onStalk x) (fun i ↦ (W.d i).onStalk x) (fun i ↦ (f.f i).onStalk x)
    (fun i v ↦ by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact congrArg (Submodule.Quotient.mk (p := zeroNear _ x))
        (Subtype.ext (funext fun y ↦ f.comm i y (s.1 y))))
  refine h0.trans ⟨fun H j v hv w hw h ↦ ?_, fun H j v w h1 h2 ↦ ?_⟩
  · obtain ⟨v', w', h1, h2⟩ := H j (Submodule.Quotient.mk ⟨v, hv⟩) (Submodule.Quotient.mk ⟨w, hw⟩)
      ((mk_eq ((V.d (j + 1 + 1)).onSections x ⟨v, hv⟩) 0).2
        (h.mono fun y hy ↦ (hy trivial).1))
      ((mk_eq ((f.f (j + 1 + 1)).onSections x ⟨v, hv⟩ + (W.d (j + 1)).onSections x ⟨w, hw⟩) 0).2
        (h.mono fun y hy ↦ (hy trivial).2))
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ w'
    have h1' := (mk_eq ⟨v, hv⟩ (-((V.d (j + 1)).onSections x s))).1 h1
    have h2' := (mk_eq ⟨w, hw⟩ ((f.f (j + 1)).onSections x s + (W.d j).onSections x t)).1 h2
    exact ⟨s.1, s.2, t.1, t.2, by filter_upwards [h1', h2'] with y a b _ using ⟨a, b⟩⟩
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have h1' := (mk_eq ((V.d (j + 1 + 1)).onSections x ⟨v, hv⟩) 0).1 h1
    have h2' := (mk_eq ((f.f (j + 1 + 1)).onSections x ⟨v, hv⟩ +
      (W.d (j + 1)).onSections x ⟨w, hw⟩) 0).1 h2
    obtain ⟨s, hs, t, ht, h⟩ := H j v hv w hw
      (by filter_upwards [h1', h2'] with y a b _ using ⟨a, b⟩)
    exact ⟨Submodule.Quotient.mk ⟨s, hs⟩, Submodule.Quotient.mk ⟨t, ht⟩,
      (mk_eq ⟨v, hv⟩ (-((V.d (j + 1)).onSections x ⟨s, hs⟩))).2 (h.mono fun y hy ↦ (hy trivial).1),
      (mk_eq ⟨w, hw⟩ ((f.f (j + 1)).onSections x ⟨s, hs⟩ + (W.d j).onSections x ⟨t, ht⟩)).2
        (h.mono fun y hy ↦ (hy trivial).2)⟩

/-- Fibrewise exactness gives exactness on germs. -/
theorem SecEx_of_FibEx (f : ComplexHom V W) (x : M) (H : FibEx f x) : SecEx f x Set.univ := by
  intro j v hv w hw h
  let a : M → ((V.X (j + 1)).F × (W.X j).F) →L[ℝ] ((V.X (j + 1 + 1)).F × (W.X (j + 1)).F) :=
    fun y ↦ (-((loc (V.d (j + 1)) x y).comp (ContinuousLinearMap.fst ℝ (V.X (j + 1)).F (W.X j).F))).prod
      ((loc (f.f (j + 1)) x y).comp (ContinuousLinearMap.fst ℝ (V.X (j + 1)).F (W.X j).F) +
        (loc (W.d j) x y).comp (ContinuousLinearMap.snd ℝ (V.X (j + 1)).F (W.X j).F))
  let b : M → ((V.X (j + 1 + 1)).F × (W.X (j + 1)).F) →L[ℝ]
      ((V.X (j + 1 + 1 + 1)).F × (W.X (j + 1 + 1)).F) :=
    fun y ↦ ((loc (V.d (j + 1 + 1)) x y).comp (ContinuousLinearMap.fst ℝ (V.X (j + 1 + 1)).F (W.X (j + 1)).F)).prod
      ((loc (f.f (j + 1 + 1)) x y).comp (ContinuousLinearMap.fst ℝ (V.X (j + 1 + 1)).F (W.X (j + 1)).F) +
        (loc (W.d (j + 1)) x y).comp (ContinuousLinearMap.snd ℝ (V.X (j + 1 + 1)).F (W.X (j + 1)).F))
  have ha : Sm n x a := Sm.clm a fun c ↦ by
    filter_upwards [loc_smooth (V.d (j + 1)) x c.1, loc_smooth (f.f (j + 1)) x c.1,
      loc_smooth (W.d j) x c.2] with y h1 h2 h3
    exact h1.neg.prodMk_space (h2.add h3)
  have hb : Sm n x b := Sm.clm b fun c ↦ by
    filter_upwards [loc_smooth (V.d (j + 1 + 1)) x c.1, loc_smooth (f.f (j + 1 + 1)) x c.1,
      loc_smooth (W.d (j + 1)) x c.2] with y h1 h2 h3
    exact h1.prodMk_space (h2.add h3)
  have ia := ofF_toF (V.X (j + 1)) x
  have ib := ofF_toF (W.X j) x
  have ic := ofF_toF (V.X (j + 1 + 1)) x
  have id := ofF_toF (W.X (j + 1)) x
  have ie := ofF_toF (V.X (j + 1 + 1 + 1)) x
  have ig := ofF_toF (W.X (j + 1 + 1)) x
  have hba : ∀ᶠ y in 𝓝 x, ∀ c, b y (a y c) = 0 := by
    filter_upwards [ic, id] with y h1 h2 c
    refine Prod.ext ?_ ?_
    · change toF _ x y ((V.d (j + 1 + 1)).app y (ofF _ x y (-(toF _ x y
        ((V.d (j + 1)).app y (ofF _ x y c.1)))))) = 0
      rw [map_neg, h1, map_neg, V.d_d, neg_zero, map_zero]
    · change toF _ x y ((f.f (j + 1 + 1)).app y (ofF _ x y (-(toF _ x y
        ((V.d (j + 1)).app y (ofF _ x y c.1)))))) +
        toF _ x y ((W.d (j + 1)).app y (ofF _ x y
          (toF _ x y ((f.f (j + 1)).app y (ofF _ x y c.1)) +
            toF _ x y ((W.d j).app y (ofF _ x y c.2))))) = 0
      rw [map_neg, h1, map_add, h2, h2, map_add, W.d_d, map_neg, f.comm, add_zero, map_neg,
        neg_add_cancel]
  have hx : ∀ c, b x c = 0 → ∃ c', a x c' = c := by
    intro c hc
    have h1 : toF _ x x ((V.d (j + 1 + 1)).app x (ofF _ x x c.1)) = 0 := congrArg Prod.fst hc
    have h2 : toF _ x x ((f.f (j + 1 + 1)).app x (ofF _ x x c.1)) +
      toF _ x x ((W.d (j + 1)).app x (ofF _ x x c.2)) = 0 := congrArg Prod.snd hc
    have h1' := congrArg (ofF _ x x) h1
    rw [ie.self_of_nhds, map_zero] at h1'
    have h2' := congrArg (ofF _ x x) h2
    rw [← map_add, ig.self_of_nhds, map_zero] at h2'
    obtain ⟨v', w', h3, h4⟩ := H j _ _ h1' h2'
    refine ⟨(toF _ x x v', toF _ x x w'), Prod.ext ?_ ?_⟩
    · change -(toF _ x x ((V.d (j + 1)).app x (ofF _ x x (toF _ x x v')))) = c.1
      rw [ia.self_of_nhds, ← map_neg, ← h3, (toF_ofF _ x).self_of_nhds]
    · change toF _ x x ((f.f (j + 1)).app x (ofF _ x x (toF _ x x v'))) +
        toF _ x x ((W.d j).app x (ofF _ x x (toF _ x x w'))) = c.2
      rw [ia.self_of_nhds, ib.self_of_nhds, ← map_add, ← h4, (toF_ofF _ x).self_of_nhds]
  obtain ⟨g, hg, hg'⟩ := localExact a b ha hb hba hx
    (fun y ↦ (toF _ x y (v y), toF _ x y (w y)))
    (by filter_upwards [(sm_iff v).1 hv, (sm_iff w).1 hw] with y h1 h2 using h1.prodMk_space h2)
    (by
      filter_upwards [ic, id, h] with y h1 h2 h3
      obtain ⟨h3, h4⟩ := h3 trivial
      refine Prod.ext ?_ ?_
      · change toF _ x y ((V.d (j + 1 + 1)).app y (ofF _ x y (toF _ x y _))) = 0
        rw [h1, h3, map_zero]
      · change toF _ x y ((f.f (j + 1 + 1)).app y (ofF _ x y (toF _ x y _))) +
          toF _ x y ((W.d (j + 1)).app y (ofF _ x y (toF _ x y _))) = 0
        rw [h1, h2, ← map_add, h4, map_zero])
  refine ⟨fun y ↦ ofF _ x y (g y).1, ofF_smooth ?_, fun y ↦ ofF _ x y (g y).2, ofF_smooth ?_, ?_⟩
  · filter_upwards [hg] with y h1
    exact contDiff_fst.contDiffAt.comp_contMDiffAt h1
  · filter_upwards [hg] with y h1
    exact contDiff_snd.contDiffAt.comp_contMDiffAt h1
  · filter_upwards [hg', ic, id] with y h1 h2 h3 _
    have h4 : toF _ x y (v y) = -(toF _ x y ((V.d (j + 1)).app y (ofF _ x y (g y).1))) :=
      congrArg Prod.fst h1
    have h5 : toF _ x y (w y) = toF _ x y ((f.f (j + 1)).app y (ofF _ x y (g y).1)) +
      toF _ x y ((W.d j).app y (ofF _ x y (g y).2)) := congrArg Prod.snd h1
    constructor
    · rw [← h2 (v y), h4, map_neg, h2]
    · rw [← h3 (w y), h5, ← map_add, h3]

variable [IsManifold (𝓡 n) ∞ M]

/-- One step: from the set where `k` coordinates vanish to the one where `k + 1` do. -/
theorem SecEx_step (f : ComplexHom V W) (x : M) (k : Fin n) (H : SecEx f x (Fl n x k)) :
    SecEx f x (Fl n x (k + 1)) := by
  intro j v hv w hw h
  obtain ⟨a, ha, ha'⟩ := hadamardS k (app_smooth (V.d (j + 1 + 1)) hv)
    (h.mono fun y h1 h2 ↦ (h1 h2).1)
  obtain ⟨b, hb, hb'⟩ := hadamardS k
    (Submodule.add_mem _ (app_smooth (f.f (j + 1 + 1)) hv) (app_smooth (W.d (j + 1)) hw))
    (h.mono fun y h1 h2 ↦ (h1 h2).2)
  have h1 := densityS k (app_smooth (V.d (j + 1 + 1 + 1)) ha) (by
    filter_upwards [ha'] with y h1 h2
    rw [← map_smul, ← h1 h2, V.d_d])
  have h2 := densityS k
    (Submodule.sub_mem _ (app_smooth (W.d (j + 1 + 1)) hb) (app_smooth (f.f (j + 1 + 1 + 1)) ha))
    (by
      filter_upwards [ha', hb'] with y h1 h2 h3
      change tau x k y • ((W.d (j + 1 + 1)).app y (b y) - (f.f (j + 1 + 1 + 1)).app y (a y)) = 0
      have h4 : (f.f (j + 1 + 1)).app y (v y) + (W.d (j + 1)).app y (w y) = tau x k y • b y :=
        h2 h3
      rw [smul_sub, ← map_smul, ← map_smul, ← h1 h3, ← h4, map_add, W.d_d, f.comm, add_zero,
        sub_self])
  obtain ⟨v₁, hv₁, w₁, hw₁, h3⟩ := H (j + 1) (-a) (Submodule.neg_mem _ ha) b hb (by
    filter_upwards [h1, h2] with y h1 h2 h3
    have h2 : (W.d (j + 1 + 1)).app y (b y) - (f.f (j + 1 + 1 + 1)).app y (a y) = 0 := h2 h3
    change (V.d (j + 1 + 1 + 1)).app y (-(a y)) = 0 ∧
      (f.f (j + 1 + 1 + 1)).app y (-(a y)) + (W.d (j + 1 + 1)).app y (b y) = 0
    rw [map_neg, map_neg, h1 h3, neg_zero, neg_add_eq_sub, h2]
    exact ⟨rfl, rfl⟩)
  let τ : smoothNear n x := ⟨tau x k, tau_smooth x k⟩
  obtain ⟨v', hv', w', hw', h4⟩ := H j (v - τ • v₁)
    (Submodule.sub_mem _ hv (Submodule.smul_mem _ τ hv₁)) (w - τ • w₁)
    (Submodule.sub_mem _ hw (Submodule.smul_mem _ τ hw₁)) (by
      filter_upwards [ha', hb', h3] with y h1 h2 h3 h4
      obtain ⟨h5, h6⟩ := h3 h4
      have h5 : -(a y) = -((V.d (j + 1 + 1)).app y (v₁ y)) := h5
      have h2 : (f.f (j + 1 + 1)).app y (v y) + (W.d (j + 1)).app y (w y) = tau x k y • b y :=
        h2 h4
      change (V.d (j + 1 + 1)).app y (v y - tau x k y • v₁ y) = 0 ∧
        (f.f (j + 1 + 1)).app y (v y - tau x k y • v₁ y) +
          (W.d (j + 1)).app y (w y - tau x k y • w₁ y) = 0
      constructor
      · rw [map_sub, map_smul, h1 h4, neg_injective h5, sub_self]
      · rw [map_sub, map_sub, map_smul, map_smul, sub_add_sub_comm, h2, h6, smul_add, sub_self])
  refine ⟨v', hv', w', hw', h4.mono fun y h5 h6 ↦ ?_⟩
  have h7 : tau x k y = 0 := sub_eq_zero.2 (h6 k (Nat.lt_succ_self _))
  obtain ⟨h8, h9⟩ := h5 fun i hi ↦ h6 i (Nat.lt_succ_of_lt hi)
  have h8 : v y - tau x k y • v₁ y = _ := h8
  have h9 : w y - tau x k y • w₁ y = _ := h9
  rw [h7, zero_smul, sub_zero] at h8 h9
  exact ⟨h8, h9⟩

/-- Exactness on germs near `x` gives exactness on the fibres at `x`. -/
theorem FibEx_of_SecEx (f : ComplexHom V W) (x : M) (H : SecEx f x Set.univ) : FibEx f x := by
  have h1 : ∀ k ≤ n, SecEx f x (Fl n x k) := by
    intro k
    induction k with
    | zero =>
      intro _ j v hv w hw h
      obtain ⟨v', hv', w', hw', h'⟩ := H j v hv w hw
        (h.mono fun y hy _ ↦ hy fun i hi ↦ absurd hi (Nat.not_lt_zero _))
      exact ⟨v', hv', w', hw', h'.mono fun y hy _ ↦ hy trivial⟩
    | succ k ih =>
      intro hk
      exact SecEx_step f x ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk))
  intro j v w hv hw
  have cst : ∀ {U : SmoothBundle.{u, v} n M} (c : U.F), (fun y ↦ ofF U x y c) ∈ sectionsNear U x :=
    fun c ↦ ofF_smooth (Filter.Eventually.of_forall fun _ ↦ contMDiffAt_const)
  have iv := (ofF_toF (V.X (j + 1 + 1)) x).self_of_nhds v
  have iw := (ofF_toF (W.X (j + 1)) x).self_of_nhds w
  obtain ⟨v', -, w', -, h⟩ := h1 n le_rfl j _ (cst (toF _ x x v)) _ (cst (toF _ x x w)) (by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x] with y hy hyF
    have : y = x := by
      refine (extChartAt (𝓡 n) x).injOn hy (mem_extChartAt_source x) ?_
      ext i
      exact hyF i i.2
    subst this
    rw [iv, iw]
    exact ⟨hv, hw⟩)
  have h2 := h.self_of_nhds fun i _ ↦ rfl
  rw [iv, iw] at h2
  exact ⟨v' x, w' x, h2⟩

theorem local_iff (f : ComplexHom V W) (x : M) :
    (∀ i, Function.Bijective (stalkCohMap f i x)) ↔ ∀ i, Function.Bijective (fibreCohMap f i x) :=
  (stalk_iff f x).trans (Iff.trans ⟨FibEx_of_SecEx f x, SecEx_of_FibEx f x⟩ (fib_iff f x).symm)

theorem qis_iff (f : ComplexHom V W) : IsQuasiIso f ↔ IsoOnFibreCohomology f :=
  forall_comm.trans ((forall_congr' (local_iff f)).trans forall_comm)

end Both

theorem modIdealMap_bijective {R P Q : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] (J : Ideal R) (g : P →ₗ[R] Q) (hg : Function.Bijective g) :
    Function.Bijective (modIdealMap J g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have h1 : g p ∈ (J • ⊤ : Submodule R Q) := (Submodule.Quotient.mk_eq_zero _).1 ha
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h2 : (J • ⊤ : Submodule R Q) = (J • ⊤ : Submodule R P).map g := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg.2]
    rw [h2] at h1
    obtain ⟨q, hq, hq'⟩ := h1
    exact hg.1 hq' ▸ hq
  · intro b
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, rfl⟩ := hg.2 q
    exact ⟨Submodule.Quotient.mk p, rfl⟩

section Example

/-- The line. -/
abbrev Ln : Type := EuclideanSpace ℝ (Fin 1)

/-- The trivial bundle of rank `m` on the line. -/
noncomputable def trivB (m : ℕ) : SmoothBundle.{0, 0} 1 Ln where
  F := Fin m → ℝ
  E := Bundle.Trivial Ln (Fin m → ℝ)

theorem triv_sec {m : ℕ} (s : Ln → (Fin m → ℝ)) (x : Ln) :
    s ∈ sectionsNear (trivB m) x ↔ Sm 1 x s :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun y ↦
    contMDiffAt_section (F := Fin m → ℝ) (E := Bundle.Trivial Ln (Fin m → ℝ)) y)

/-- Multiplication by a smooth function after a constant linear map. -/
noncomputable def scHom {a b : ℕ} (g : Ln → ℝ) (hg : ContDiff ℝ ∞ g)
    (L : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ)) : BundleHom (trivB a) (trivB b) where
  app x := g x • L.toLinearMap
  smooth := by
    intro p
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, Fin a → ℝ)) ((𝓡 1).prod 𝓘(ℝ, Fin a → ℝ)) ∞
        (id : TotalSpace (Fin a → ℝ) (Bundle.Trivial Ln (Fin a → ℝ)) → _) p := contMDiffAt_id
    have h1 := (contMDiffAt_totalSpace (F := Fin a → ℝ)
      (E := Bundle.Trivial Ln (Fin a → ℝ))).1 h1
    refine (contMDiffAt_totalSpace (F := Fin b → ℝ) (E := Bundle.Trivial Ln (Fin b → ℝ))).2
      ⟨h1.1, ?_⟩
    exact contDiff_smul.contDiffAt.comp_contMDiffAt
      ((hg.contDiffAt.comp_contMDiffAt h1.1).prodMk_space
        (L.contDiff.contDiffAt.comp_contMDiffAt h1.2))

/-- The ranks: one in degrees zero and one, zero elsewhere. -/
def rk (i : ℤ) : ℕ := if i = 0 ∨ i = 1 then 1 else 0

theorem rk_zero {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) (v w : Fin (rk i) → ℝ) : v = w := by
  have h : rk i = 0 := if_neg (by tauto)
  funext a
  exact absurd a.2 (by omega)

theorem rk_le {i : ℤ} (a b : Fin (rk i)) : a = b := by
  have h : rk i ≤ 1 := by unfold rk; split_ifs <;> omega
  exact Fin.ext (by omega)

/-- The map taking a vector to the constant vector of the sum of its entries. -/
noncomputable def sumL (a b : ℕ) : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun _ ↦ ∑ i, LinearMap.proj i)

theorem sumL_apply {a b : ℕ} (v : Fin a → ℝ) (c : Fin b) : sumL a b v c = ∑ i, v i := by
  simp [sumL]

theorem sum_rk {i : ℤ} (v : Fin (rk i) → ℝ) (a : Fin (rk i)) : ∑ b, v b = v a := by
  rw [Finset.sum_eq_single a (fun b _ h ↦ absurd (rk_le b a) h) (by simp)]

theorem coord_smooth : ContDiff ℝ ∞ (fun y : Ln ↦ y 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- The coefficient of the differential. -/
noncomputable def cf (p : ℕ) (i : ℤ) (y : Ln) : ℝ := if i = 0 then y 0 ^ p else 0

theorem cf_smooth (p : ℕ) (i : ℤ) : ContDiff ℝ ∞ (cf p i) := by
  unfold cf
  split_ifs
  · exact coord_smooth.pow p
  · exact contDiff_const

/-- The complex `O → O` in degrees zero and one with differential the `p`-th power of `t`. -/
noncomputable def Kx (p : ℕ) : BundleComplex.{0, 0} 1 Ln where
  X i := trivB (rk i)
  d i := scHom (cf p i) (cf_smooth p i) (sumL _ _)
  d_d i x v := by
    change cf p (i + 1) x • sumL _ _ (cf p i x • sumL _ _ v) = 0
    by_cases h : i = 0
    · rw [show cf p (i + 1) x = 0 from if_neg (by omega), zero_smul]
    · rw [show cf p i x = 0 from if_neg h, zero_smul, map_zero, smul_zero]

theorem Kx_d0 {p : ℕ} {i : ℤ} {x : Ln} (h : cf p i x = 0) (v : ((Kx p).X i).E x) :
    ((Kx p).d i).app x v = 0 := by
  have h1 : ∀ v : Fin (rk i) → ℝ, cf p i x • sumL (rk i) (rk (i + 1)) v = 0 := fun v ↦ by
    rw [h, zero_smul]
  exact h1 v

/-- The coefficient of the map of complexes. -/
noncomputable def cg (i : ℤ) (y : Ln) : ℝ := if i = 0 then y 0 else 1

theorem cg_smooth (i : ℤ) : ContDiff ℝ ∞ (cg i) := by
  unfold cg
  split_ifs
  · exact coord_smooth
  · exact contDiff_const

/-- Sasha's map `(t, 1)`. -/
noncomputable def sm : ComplexHom (Kx 2) (Kx 1) where
  f i := scHom (cg i) (cg_smooth i) (ContinuousLinearMap.id ℝ _)
  comm i x := by
    intro (v : Fin (rk i) → ℝ)
    change cg (i + 1) x • (cf 2 i x • sumL (rk i) (rk (i + 1)) v) =
      cf 1 i x • sumL (rk i) (rk (i + 1)) (cg i x • v)
    by_cases h : i = 0
    · rw [show cg (i + 1) x = 1 from if_neg (by omega), one_smul, map_smul, smul_smul,
        show cf 2 i x = x 0 ^ 2 from if_pos h, show cf 1 i x = x 0 ^ 1 from if_pos h,
        show cg i x = x 0 from if_pos h]
      rw [pow_one, pow_two]
    · rw [show cf 2 i x = 0 from if_neg h, show cf 1 i x = 0 from if_neg h, zero_smul, zero_smul,
        smul_zero]

theorem sm_f0 {i : ℤ} {x : Ln} (h : cg i x = 0) (v : ((Kx 2).X i).E x) :
    (sm.f i).app x v = 0 := by
  have h1 : ∀ v : Fin (rk i) → ℝ, cg i x • v = 0 := fun v ↦ by rw [h, zero_smul]
  exact h1 v

theorem sm_f1 {i : ℤ} {x : Ln} (h : cg i x = 1) (v : Fin (rk i) → ℝ) :
    (sm.f i).app x v = v := by
  have h1 : ∀ v : Fin (rk i) → ℝ, cg i x • v = v := fun v ↦ by rw [h, one_smul]
  exact h1 v

/-- In degree zero the kernel of multiplication by a power of `t` is zero. -/
theorem ker_pow {p : ℕ} {y : Ln} (v : Fin (rk (-1 + 1)) → ℝ)
    (hy : cf p (-1 + 1) y • sumL (rk (-1 + 1)) (rk (-1 + 1 + 1)) v = 0) : y 0 • v = 0 := by
  have e : cf p (-1 + 1) y = y 0 ^ p := if_pos (by norm_num)
  funext a
  have h3 := congrFun hy ⟨0, by decide⟩
  rw [e, Pi.smul_apply, sumL_apply, sum_rk v a] at h3
  change y 0 * v a = 0
  rcases smul_eq_zero.1 h3 with h4 | h4
  · rw [eq_zero_of_pow_eq_zero h4, zero_mul]
  · rw [h4, mul_zero]

theorem sm_fibEx {x : Ln} (hx : x 0 ≠ 0) : FibEx sm x := by
  intro j (v : Fin (rk (j + 1 + 1)) → ℝ) (w : Fin (rk (j + 1)) → ℝ)
    (hv : cf 2 (j + 1 + 1) x • sumL (rk (j + 1 + 1)) (rk (j + 1 + 1 + 1)) v = 0)
    (hw : cg (j + 1 + 1) x • v + cf 1 (j + 1) x • sumL (rk (j + 1)) (rk (j + 1 + 1)) w = 0)
  change ∃ (v' : Fin (rk (j + 1)) → ℝ) (w' : Fin (rk j) → ℝ),
    v = -(cf 2 (j + 1) x • sumL (rk (j + 1)) (rk (j + 1 + 1)) v') ∧
    w = cg (j + 1) x • v' + cf 1 j x • sumL (rk j) (rk (j + 1)) w'
  by_cases h1 : j = -1
  · subst h1
    have e1 : cg (-1 + 1 + 1) x = 1 := if_neg (by norm_num)
    have e2 : cf 1 (-1 + 1) x = x 0 ^ 1 := if_pos (by norm_num)
    have e3 : cf 2 (-1 + 1) x = x 0 ^ 2 := if_pos (by norm_num)
    have e4 : cg (-1 + 1) x = x 0 := if_pos (by norm_num)
    have e5 : cf 1 (-1) x = 0 := if_neg (by norm_num)
    rw [e1, e2, one_smul] at hw
    refine ⟨(x 0)⁻¹ • w, 0, ?_, ?_⟩
    · rw [e3, map_smul, smul_smul, eq_neg_of_add_eq_zero_left hw]
      congr 2
      field_simp
    · rw [e4, e5, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hx, one_smul]
  · have e4 : cg (j + 1) x = 1 := if_neg (by omega)
    have e3 : cf 2 (j + 1) x = 0 := if_neg (by omega)
    refine ⟨w, 0, ?_, by rw [e4, one_smul, map_zero, smul_zero, add_zero]⟩
    rw [e3, zero_smul, neg_zero]
    by_cases h2 : j = -2
    · subst h2
      funext a
      have h3 := congrFun hv ⟨0, by decide⟩
      have e6 : cf 2 (-2 + 1 + 1) x = x 0 ^ 2 := if_pos (by norm_num)
      rw [e6, Pi.smul_apply, sumL_apply, sum_rk v a] at h3
      exact (smul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hx)
    · exact rk_zero (by omega) (by omega) _ _

theorem Fl_zero' {x y : Ln} : y ∈ Fl 1 x (0 : Fin 1) := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

theorem coh_sub {p : ℕ} {i : ℤ} (hi : i ≠ 0) {x : Ln} (hx : x 0 = 0) :
    Subsingleton (Coh (((Kx p).d i).onStalk x) (((Kx p).d (i + 1)).onStalk x)) := by
  have key : ∀ a : Coh (((Kx p).d i).onStalk x) (((Kx p).d (i + 1)).onStalk x), a = 0 := by
    intro a
    obtain ⟨⟨s', hs⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ s'
    have hs' := (mk_eq (((Kx p).d (i + 1)).onSections x s) 0).1 hs
    have h0 : (Submodule.Quotient.mk s : Stalk ((Kx p).X (i + 1)) x) = Submodule.Quotient.mk 0 := by
      rw [mk_eq]
      by_cases h1 : i = -1
      · subst h1
        have h2 : ∀ᶠ y in 𝓝 x, y ∈ Fl 1 x (0 : Fin 1) → tau x (0 : Fin 1) y • s.1 y = 0 := by
          filter_upwards [hs'] with y hy _
          have et : tau x (0 : Fin 1) y = y 0 := by
            change y 0 - x 0 = y 0
            rw [hx, sub_zero]
          rw [et]
          exact ker_pow (s.1 y) hy
        exact (densityS (0 : Fin 1) s.2 h2).mono fun y hy ↦ hy Fl_zero'
      · exact Filter.Eventually.of_forall fun y ↦ rk_zero (i := i + 1) (by omega) (by omega) (s.1 y) 0
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨0, ?_⟩
    rw [map_zero]
    exact h0.symm
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

theorem modIdealMap_bij' {R P Q : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] (J : Ideal R) (g : P →ₗ[R] Q) (hg : Function.Surjective g)
    (h : ∀ p, g p ∈ (J • ⊤ : Submodule R Q) → p ∈ (J • ⊤ : Submodule R P)) :
    Function.Bijective (modIdealMap J g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 (h p ((Submodule.Quotient.mk_eq_zero _).1 ha))
  · intro b
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, rfl⟩ := hg q
    exact ⟨Submodule.Quotient.mk p, rfl⟩

theorem Kx_d1 (p : ℕ) {x : Ln} (s : sectionsNear ((Kx p).X (0 + 1)) x) :
    ((Kx p).d (0 + 1)).onStalk x (Submodule.Quotient.mk s) = 0 :=
  (mk_eq (((Kx p).d (0 + 1)).onSections x s) 0).2 (Filter.Eventually.of_forall fun y ↦
    Kx_d0 (if_neg (by norm_num)) (s.1 y))

section Cls

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (V : BundleComplex.{u, v} n M) {i : ℤ} {x : M}
  (hd : ∀ s : sectionsNear (V.X (i + 1)) x,
    (V.d (i + 1)).onStalk x (Submodule.Quotient.mk s) = 0)

/-- The cohomology class of a section, when the next differential is zero. -/
def clsG (s : sectionsNear (V.X (i + 1)) x) :
    Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x) :=
  Submodule.Quotient.mk ⟨Submodule.Quotient.mk s, hd s⟩

theorem clsG_surj (c : Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x)) :
    ∃ s, clsG V hd s = c := by
  obtain ⟨⟨s', hs⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ s'
  exact ⟨s, rfl⟩

/-- Membership in the multiples of the ideal of `x`. -/
def InM (c : Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x)) : Prop :=
  c ∈ (vanishingAt n x • ⊤ : Submodule (smoothNear n x)
    (Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x)))

theorem clsG_ideal (c : Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x))
    (hc : InM V c) :
    ∃ s : sectionsNear (V.X (i + 1)) x, s.1 x = 0 ∧ clsG V hd s = c := by
  refine Submodule.smul_induction_on hc ?_ ?_
  · intro g hg c _
    obtain ⟨s, rfl⟩ := clsG_surj V hd c
    refine ⟨g • s, ?_, rfl⟩
    change g.1 x • s.1 x = 0
    rw [show g.1 x = 0 from hg, zero_smul]
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    refine ⟨s + t, ?_, rfl⟩
    change s.1 x + t.1 x = 0
    rw [hs, ht, add_zero]

theorem clsG_mem (v one : sectionsNear (V.X (i + 1)) x) (g : smoothNear n x) (hg : g.1 x = 0)
    (h : ∀ y, v.1 y = g.1 y • one.1 y) :
    InM V (clsG V hd v) := by
  have hv1 : v = g • one := Subtype.ext (funext h)
  have h1 : clsG V hd v = g • clsG V hd one := by rw [hv1]; rfl
  rw [h1]
  exact Submodule.smul_mem_smul hg Submodule.mem_top

theorem ladderG (W : BundleComplex.{u, v} n M)
    (φ : Coh ((V.d i).onStalk x) ((V.d (i + 1)).onStalk x) →ₗ[smoothNear n x]
      Coh ((W.d i).onStalk x) ((W.d (i + 1)).onStalk x)) (h1 : Function.Surjective φ)
    (h2 : ∀ c, InM W (φ c) → InM V c) : Function.Bijective (modIdealMap (vanishingAt n x) φ) :=
  modIdealMap_bij' _ _ h1 h2

end Cls

/-- The class in degree one of a section. -/
noncomputable def cls (p : ℕ) {x : Ln} (s : sectionsNear (trivB (rk (0 + 1))) x) :
    Coh (((Kx p).d 0).onStalk x) (((Kx p).d (0 + 1)).onStalk x) :=
  clsG (Kx p) (Kx_d1 p) s

/-- At the origin all representatives of a class in degree one have the same value. -/
theorem cls_val {p : ℕ} (hp : p ≠ 0) {x : Ln} (hx : x 0 = 0)
    (s t : sectionsNear (trivB (rk (0 + 1))) x) (h : cls p s = cls p t) : s.1 x = t.1 x := by
  obtain ⟨r', hr⟩ := (Submodule.Quotient.eq _).1 h
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r'
  have h3 := ((mk_eq (((Kx p).d 0).onSections x r) (s - t)).1 hr).self_of_nhds
  have h4 : ((Kx p).d 0).app x (r.1 x) = s.1 x - t.1 x := h3
  rw [Kx_d0 ((if_pos rfl).trans (by rw [hx, zero_pow hp]))] at h4
  exact (sub_eq_zero.1 h4.symm)

theorem cls_mem (p : ℕ) {x : Ln} (v : sectionsNear (trivB (rk (0 + 1))) x) (hvx : v.1 x = 0) :
    InM (Kx p) (cls p v) := by
  let z : Fin (rk (0 + 1)) := ⟨0, by decide⟩
  have hvs : Sm 1 x v.1 := (triv_sec v.1 x).1 v.2
  let g : smoothNear 1 x := ⟨fun y ↦ v.1 y z, by
    filter_upwards [hvs] with y hy
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (rk (0 + 1)) ↦ ℝ)
      z).contDiff.contDiffAt.comp_contMDiffAt hy⟩
  let one : sectionsNear (trivB (rk (0 + 1))) x := ⟨fun _ _ ↦ (1 : ℝ),
    (triv_sec _ x).2 (Filter.Eventually.of_forall fun _ ↦ contMDiffAt_const)⟩
  exact clsG_mem (Kx p) (Kx_d1 p) v one g (congrFun hvx z) (fun y ↦ funext fun a ↦ by
    change v.1 y a = v.1 y z * 1
    rw [mul_one, rk_le a z])

theorem sm_cls {x : Ln} (s : sectionsNear (trivB (rk (0 + 1))) x) :
    stalkCohMap sm 0 x (cls 2 s) = cls 1 s := by
  have hf : (sm.f (0 + 1)).onSections x s = s :=
    Subtype.ext (funext fun y ↦ sm_f1 (if_neg (by norm_num)) (s.1 y))
  have h1 : stalkCohMap sm 0 x (cls 2 s) = cls 1 ((sm.f (0 + 1)).onSections x s) := rfl
  exact h1.trans (congrArg (cls 1) hf)

theorem cls_surj (p : ℕ) {x : Ln}
    (c : Coh (((Kx p).d 0).onStalk x) (((Kx p).d (0 + 1)).onStalk x)) : ∃ s, cls p s = c :=
  clsG_surj (Kx p) (Kx_d1 p) c

theorem cls_ideal (p : ℕ) {x : Ln}
    (c : Coh (((Kx p).d 0).onStalk x) (((Kx p).d (0 + 1)).onStalk x))
    (hc : InM (Kx p) c) :
    ∃ s : sectionsNear (trivB (rk (0 + 1))) x, s.1 x = 0 ∧ cls p s = c :=
  clsG_ideal (Kx p) (Kx_d1 p) c hc

theorem sm_mem (p q : ℕ) (hp : p ≠ 0) {x : Ln} (hx : x 0 = 0)
    (v : sectionsNear (trivB (rk (0 + 1))) x)
    (hc : InM (Kx p) (cls p v)) : InM (Kx q) (cls q v) := by
  obtain ⟨s, hs, hs'⟩ := cls_ideal p _ hc
  exact cls_mem q v ((cls_val hp hx v s hs'.symm).trans hs)

theorem ladder (p q : ℕ) (hp : p ≠ 0) {x : Ln} (hx : x 0 = 0)
    (φ : Coh (((Kx q).d 0).onStalk x) (((Kx q).d (0 + 1)).onStalk x) →ₗ[smoothNear 1 x]
      Coh (((Kx p).d 0).onStalk x) (((Kx p).d (0 + 1)).onStalk x))
    (hφ : ∀ s, φ (cls q s) = cls p s) :
    Function.Bijective (modIdealMap (vanishingAt 1 x) φ) := by
  refine ladderG (Kx q) (Kx p) φ (fun c ↦ ?_) (fun c hc ↦ ?_)
  · obtain ⟨s, rfl⟩ := cls_surj p c
    exact ⟨cls q s, hφ s⟩
  · obtain ⟨v, rfl⟩ := cls_surj q c
    rw [hφ] at hc
    exact sm_mem p q hp hx v hc

theorem sm_sheafFibres : IsoOnSheafFibres sm := by
  intro i x
  by_cases hx : x 0 = 0
  swap
  · exact modIdealMap_bijective _ _ ((stalk_iff sm x).2 (SecEx_of_FibEx sm x (sm_fibEx hx)) i)
  by_cases hi : i = 0
  swap
  · have h1 := coh_sub (p := 2) hi hx
    have h2 := coh_sub (p := 1) hi hx
    exact modIdealMap_bijective _ _ ⟨fun a b _ ↦ h1.elim a b, fun b ↦ ⟨0, h2.elim _ _⟩⟩
  subst hi
  exact ladder 1 2 one_ne_zero hx (stalkCohMap sm 0 x) sm_cls

theorem sm_not_qis : ¬ IsQuasiIso sm := by
  intro h
  have h1 := (fib_iff sm 0).1 fun i ↦ (qis_iff sm).1 h i 0
  have e1 : cf 2 (-2 + 1 + 1) (0 : Ln) = 0 := (if_pos (by norm_num)).trans (zero_pow two_ne_zero)
  have e2 : cg (-2 + 1 + 1) (0 : Ln) = 0 := if_pos (by norm_num)
  obtain ⟨v', -, h2, -⟩ := h1 (-2) (fun _ ↦ (1 : ℝ)) 0 (Kx_d0 e1 _) (by
      rw [map_zero, add_zero]
      exact sm_f0 e2 _)
  rw [Kx_d0 (if_neg (by norm_num)) v', neg_zero] at h2
  exact one_ne_zero (congrFun h2 ⟨0, by decide⟩)

end Example

theorem sol :
    (∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] (V W : BundleComplex.{u, v} n M) (f : ComplexHom V W),
      (IsQuasiIso f ↔ IsoOnFibreCohomology f) ∧ (IsQuasiIso f → IsoOnSheafFibres f)) ∧
    ∃ (V W : BundleComplex.{0, 0} 1 (EuclideanSpace ℝ (Fin 1))) (f : ComplexHom V W),
      (∀ i, Module.finrank ℝ (V.X i).F = if i = 0 ∨ i = 1 then 1 else 0) ∧
      (∀ i, Module.finrank ℝ (W.X i).F = if i = 0 ∨ i = 1 then 1 else 0) ∧
      IsoOnSheafFibres f ∧ ¬ IsQuasiIso f :=
  ⟨fun _ _ _ _ _ _ _ f ↦ ⟨qis_iff f, fun h i x ↦ modIdealMap_bijective _ _ (h i x)⟩,
    Kx 2, Kx 1, sm, fun i ↦ Module.finrank_fin_fun (R := ℝ) (n := rk i),
    fun i ↦ Module.finrank_fin_fun (R := ℝ) (n := rk i), sm_sheafFibres, sm_not_qis⟩

end OMA.P_mo_446067_c2

theorem OMA.solution : type_of% @OMA.S_mo_446067_c2.main := @OMA.P_mo_446067_c2.sol
