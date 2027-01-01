import OMAStatements.S_mo_373897_c2
open Filter Topology Metric OMA.S_mo_373897_c2

private lemma regAnalytic : AnalyticAt ℂ regularZeta 1 := by
  have he : (fun s => (s - 1) * riemannZeta s) =ᶠ[𝓝[≠] (1 : ℂ)] regularZeta := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (if_neg (show s ≠ 1 from hs)).symm
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s ≠ 1 := hs
    apply ((differentiableAt_id.sub_const (1 : ℂ)).mul
      (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with t ht
    exact if_neg ht
  · rw [continuousAt_iff_punctured_nhds, show regularZeta 1 = 1 by simp [regularZeta]]
    exact riemannZeta_residue_one.congr' he

private lemma kernelAnalytic : AnalyticAt ℂ (Function.uncurry kernel) (1, 0) := by
  have h : regularZeta 1 ∈ Complex.slitPlane := by
    simp [regularZeta]
  have a : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.log (regularZeta p.1)) (1, 0) :=
    ((analyticAt_clog h).comp regAnalytic).comp (f := fun p : ℂ × ℂ => p.1) (x := (1, 0)) analyticAt_fst
  exact (analyticAt_snd.mul a).cexp.div analyticAt_fst one_ne_zero

private lemma partialAnalytic (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) (h : AnalyticAt ℂ F p)
    (k : ℕ) : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      iteratedDeriv k (fun s => F (s, q.2)) q.1) p := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let D := fun q : ℂ × ℂ => iteratedDeriv k (fun s => F (s, q.2)) q.1
    have ha : AnalyticAt ℂ D p := ih
    have hb := (ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt
      (x := fderiv ℂ D p)
    apply (hb.comp ha.fderiv).congr
    filter_upwards [ha.eventually_analyticAt] with q hq
    rw [iteratedDeriv_succ]
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv.symm

private lemma gammaBound (z : ℂ) (hz : ‖z‖ ≤ 1) (hg : ‖(Complex.Gamma z)⁻¹‖ ≤ 1)
    (k : ℕ) : ‖(Complex.Gamma (z - k))⁻¹‖ ≤ ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
      show z - (↑(k + 1) : ℂ) + 1 = z - k by push_cast; ring, norm_mul,
      Nat.factorial_succ (k + 1), Nat.cast_mul]
    apply mul_le_mul _ ih (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast, Nat.cast_succ (k + 1)]
    linarith

private lemma sliceAnalytic {F : ℂ × ℂ → ℂ} {s z : ℂ}
    (h : AnalyticAt ℂ F (s, z)) : AnalyticAt ℂ (fun t => F (t, z)) s :=
  h.comp (f := fun t => (t, z)) (x := s) (analyticAt_id.prod analyticAt_const)

private lemma onDisk {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : ∀ z ∈ closedBall c r, AnalyticAt ℂ f z) : DiffContOnCl ℂ f (ball c r) :=
  DifferentiableOn.diffContOnCl fun z hz =>
    (h z (closure_ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt

theorem OMA.solution : type_of% @OMA.S_mo_373897_c2.main := by
  intro H hH
  let F := fun p : ℂ × ℂ => H p.1 p.2 * kernel p.1 p.2
  have hf : AnalyticAt ℂ F (1, 0) := hH.mul kernelAnalytic
  let M := ‖H 1 0‖ + 1
  have hM : ‖F (1, 0)‖ < M := by simp [F, M, kernel]
  have hg := Complex.differentiable_one_div_Gamma.continuous.continuousAt
    (x := (0 : ℂ))
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 0),
      AnalyticAt ℂ F p ∧ ‖F p‖ < M ∧ ‖p.2‖ < 1 ∧ ‖(Complex.Gamma p.2)⁻¹‖ < 1 := by
    have hs : ContinuousAt (fun p : ℂ × ℂ => p.2) (1, 0) := continuous_snd.continuousAt
    exact hf.eventually_analyticAt.and ((hf.continuousAt.norm.eventually (gt_mem_nhds hM)).and
      ((hs.norm.eventually (gt_mem_nhds (by simp))).and
        ((hg.comp (f := fun p : ℂ × ℂ => p.2) (x := (1, 0)) hs).norm.eventually
          (gt_mem_nhds (by simp [Complex.Gamma_zero])))))
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have box (s z : ℂ) (hs : s ∈ closedBall 1 r) (hz : z ∈ closedBall 0 r) :=
    hb (x := (s, z)) (show (s, z) ∈ closedBall ((1, 0) : ℂ × ℂ) r from by
      rw [mem_closedBall, Prod.dist_eq]; exact max_le hs hz)
  refine ⟨r, hr, ?_⟩
  intro k m
  let L := fun z : ℂ => (Complex.Gamma (z - k))⁻¹ *
    (iteratedDeriv k (fun s => F (s, z)) 1 / (k.factorial : ℂ))
  have eqL : coefficient H k =ᶠ[𝓝 0] L := by
    have ht : Tendsto (fun z : ℂ => ((1 : ℂ), z)) (𝓝 0) (𝓝 (1, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hH.eventually_analyticAt,
      ht.eventually kernelAnalytic.eventually_analyticAt] with z h1 h2
    have e := iteratedDeriv_mul (n := k) (sliceAnalytic h1).contDiffAt
      (sliceAnalytic h2).contDiffAt
    unfold coefficient L
    exact congrArg (fun v : ℂ => (Complex.Gamma (z - k))⁻¹ * (v / (k.factorial : ℂ))) e.symm
  rw [eqL.iteratedDeriv_eq]
  have ha : DiffContOnCl ℂ L (ball 0 r) := by
    apply onDisk
    intro z hz
    have hd := partialAnalytic F (1, z) (box 1 z (mem_closedBall_self hr.le) hz).1 k
    have hd' := hd.comp (f := fun t : ℂ => ((1 : ℂ), t)) (x := z)
      (analyticAt_const.prod analyticAt_id)
    have hg' := (Complex.differentiable_one_div_Gamma.analyticAt (z - k)).comp
      (f := fun t : ℂ => t - k) (x := z) (analyticAt_id.sub analyticAt_const)
    exact hg'.mul (hd'.div analyticAt_const (by exact_mod_cast Nat.factorial_ne_zero k))
  have bound (z : ℂ) (hz : z ∈ sphere 0 r) :
      ‖L z‖ ≤ ((k + 1).factorial : ℝ) * (M / r ^ k) := by
    have hz' := sphere_subset_closedBall hz
    obtain ⟨_, _, h1, h2⟩ := box 1 z (mem_closedBall_self hr.le) hz'
    have hs : DiffContOnCl ℂ (fun s => F (s, z)) (ball 1 r) :=
      onDisk fun s h => sliceAnalytic (box s z h hz').1
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hs
      (C := M) (fun s h => (box s z (sphere_subset_closedBall h) hz').2.1.le)
    unfold L
    rw [norm_mul, norm_div, Complex.norm_natCast]
    apply mul_le_mul (gammaBound z h1.le h2.le k) _ (by positivity) (by positivity)
    have hk : 0 < (k.factorial : ℝ) := by positivity
    exact (div_le_iff₀ hk).mpr (hc.trans_eq (by ring))
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr ha bound).trans_eq ?_
  rw [pow_add]
  unfold M
  ring
