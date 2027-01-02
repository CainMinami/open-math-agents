import OMAStatements.S_mo_401977_c2

open MeasureTheory ProbabilityTheory Cardinal Filter Set Topology OMA.S_mo_401977_c2
open scoped ContDiff

private theorem remainder_limit {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Tendsto (fun h : ℝ => (f (x+h) - f x - h * jet f x 1 - h^2 / 2 * jet f x 2) / h^2)
      (𝓝 0) (𝓝 0) := by
  have ht := (taylor_isLittleO_univ (x₀ := x) (n := 2) (hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).tendsto_div_nhds_zero
  have hx : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0))
  refine (ht.comp hx).congr fun h => ?_
  simp only [Function.comp_apply, add_sub_cancel_left, jet]
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  norm_num [iteratedDerivWithin_univ]
  ring

private theorem rightJet {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (he : f =ᶠ[𝓝[≥] x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici x) (hf.of_le hn) self_mem_Ici,
      ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici x) (hg.of_le hn) self_mem_Ici]
  exact he.iteratedDerivWithin_eq (he.eq_of_nhdsWithin self_mem_Ici)

private theorem propagate {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : f =ᶠ[𝓝[≥] a] (fun _ => 0))
    (hr : ∀ x > a, ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ f =ᶠ[𝓝[≥] x] g) :
    EqOn f (fun _ => 0) (Ici a) := by
  let S := {x : ℝ | ∀ n : ℕ, iteratedDeriv n f x = 0}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_eq
      (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)))
      continuous_const
  have start : a ∈ S := by
    intro n
    simpa using rightJet hf.contDiffAt contDiffAt_const ha n
  intro b hb
  have hsub : Icc a b ⊆ S := by
    refine (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin start ?_
    rintro x ⟨hx, hax, _⟩
    have hzero : f =ᶠ[𝓝[≥] x] (fun _ => 0) := by
      rcases hax.eq_or_lt with rfl | hlt
      · exact ha
      obtain ⟨g, hg, he⟩ := hr x hlt
      have ht : analyticOrderAt g x = ⊤ := by
        rw [ENat.eq_top_iff_forall_ge]
        intro n
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
        intro i _
        exact (rightJet hf.contDiffAt hg.contDiffAt he i).symm.trans (hx i)
      exact he.trans ((analyticOrderAt_eq_top.mp ht).filter_mono nhdsWithin_le_nhds)
    have hz : f =ᶠ[𝓝[>] x] (fun _ => 0) :=
      hzero.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [eventually_eventually_nhdsWithin.mpr hz, self_mem_nhdsWithin] with y hy hxy
    have hy' : f =ᶠ[𝓝 y] (fun _ => 0) := by
      rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (show x < y from hxy))] at hy
    intro n
    simpa using hy'.iteratedDeriv_eq n
  simpa using hsub ⟨hb, le_rfl⟩ 0

private noncomputable def testInc (h : ℝ) (p : (ℕ → ℝ) × ℝ) : ℝ :=
  min 1 |(p.2 - h * p.1 1 - h^2 / 2 * p.1 2) / h^2|

private theorem flat {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ → ℝ) (hf : ∀ᵐ w ∂μ, ContDiff ℝ ∞ (F w)) (x : ℝ)
    (law : ∀ h : ℝ, 0 < h →
      IdentDistrib (fun w => (jet (F w) x, F w (x+h) - F w x))
        (fun w => (jet (F w) x, F w x - F w (x-h))) μ μ) :
    ∀ᵐ w ∂μ, jet (F w) x 2 = 0 := by
  let A := fun (h : ℝ) w => testInc h (jet (F w) x, F w (x+h) - F w x)
  let B := fun (h : ℝ) w => testInc h (jet (F w) x, F w x - F w (x-h))
  let C := fun w => min 1 |jet (F w) x 2|
  have eq (h : ℝ) (hh : 0 < h) : IdentDistrib (A h) (B h) μ μ :=
    (law h hh).comp (u := testInc h) (by unfold testInc; fun_prop)
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have bd (z : ℝ) : ‖min 1 |z|‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact min_le_left _ _
  have ha : Tendsto (fun h => ∫ w, A h w ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := A) (f := fun _ => 0)
      (fun _ => 1) (pos.mono fun h hh => (eq h hh).aestronglyMeasurable_fst)
      (.of_forall fun h => .of_forall fun w => bd _) (integrable_const _) ?_
    filter_upwards [hf] with w hw
    simpa [A, testInc] using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((remainder_limit hw x).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).abs
  have hb : Tendsto (fun h => ∫ w, B h w ∂μ) (𝓝[>] 0) (𝓝 (∫ w, C w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := B) (f := C)
      (fun _ => 1) (pos.mono fun h hh => (eq h hh).symm.aestronglyMeasurable_fst)
      (.of_forall fun h => .of_forall fun w => bd _) (integrable_const _) ?_
    filter_upwards [hf] with w hw
    have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).neg
    have ht := ((remainder_limit hw x).comp hn).neg.sub
      (tendsto_const_nhds (x := jet (F w) x 2))
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).min ht.abs
    simp only [neg_zero, zero_sub, abs_neg] at hl
    refine hl.congr' (pos.mono fun h hh => ?_)
    simp only [B, testInc, Function.comp_apply, sub_eq_add_neg]
    congr 2
    field_simp
    ring
  have hi : ∫ w, C w ∂μ = 0 := by
    simpa using tendsto_nhds_unique hb (ha.congr' (pos.mono fun h hh => (eq h hh).integral_eq))
  have hm : AEStronglyMeasurable C μ :=
    ((law 1 one_pos).comp (u := fun p : (ℕ → ℝ) × ℝ => min 1 |p.1 2|) (by fun_prop)).aestronglyMeasurable_fst
  have hc : Integrable C μ := (integrable_const (1 : ℝ)).mono' hm (.of_forall fun w => bd _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun w => show 0 ≤ C w by unfold C; positivity) hc).mp hi
  filter_upwards [hz] with w hw
  by_contra h
  exact (ne_of_gt (lt_min one_pos (abs_pos.mpr h))) hw

theorem OMA.solution : type_of% @OMA.S_mo_401977_c2.main := by
  classical
  constructor
  · intro a j D inst observe hs
    choose u v huv using fun x => exists_pair_ne (D x)
    let encode : Set (Ioi a) → ∀ x, D x := fun s x => if x ∈ s then u x else v x
    have hi : Function.Injective encode := by
      intro s t e
      ext x
      have he := congrFun e x
      by_cases h : x ∈ s <;> by_cases k : x ∈ t <;>
        simp [encode, h, k, huv x, (huv x).symm] at he ⊢
    let sample : {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ jet f a = j} → ℚ → ℝ :=
      fun f q => f.val q
    have ht : Function.Injective sample := by
      intro f g e
      exact Subtype.ext (Rat.denseRange_cast.equalizer f.property.1.continuous
        g.property.1.continuous e)
    have h := (mk_le_of_injective hi).trans
      ((mk_le_of_surjective hs).trans (mk_le_of_injective ht))
    rw [mk_set, mk_Ioi_real, mk_arrow, lift_id, lift_id, mk_real,
      mk_eq_aleph0 ℚ, continuum_power_aleph0] at h
    exact (Cardinal.cantor _).not_ge h
  constructor
  · intro a f g hf hg ha hr x hx
    exact sub_eq_zero.mp (propagate (hf.sub hg) (ha.mono fun y hy => sub_eq_zero.mpr hy) hr hx)
  · intro Ω _ μ _ F hf law
    have hz : ∀ᵐ w ∂μ, ∀ q : ℚ, jet (F w) q 2 = 0 :=
      ae_all_iff.mpr fun q => flat μ F hf q (law q)
    filter_upwards [hf, hz] with w hw hq
    have h2 : iteratedDeriv 2 (F w) = fun _ => 0 :=
      Rat.denseRange_cast.equalizer (hw.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
        continuous_const (funext hq)
    have hd : Differentiable ℝ (deriv (F w)) := by
      simpa using hw.differentiable_iteratedDeriv 1 (by simp)
    have hc := is_const_of_deriv_eq_zero hd (fun x => by
      simpa [iteratedDeriv_succ] using congrFun h2 x)
    refine ⟨F w 0, deriv (F w) 0, fun x => ?_⟩
    have hdif (y : ℝ) : HasDerivAt (fun t => F w t - deriv (F w) 0 * t) 0 y := by
      simpa [hc y 0] using! (((hw.differentiable (by simp)) y).hasDerivAt.sub
        ((hasDerivAt_id' y).const_mul (deriv (F w) 0)))
    have he := is_const_of_deriv_eq_zero (fun y => (hdif y).differentiableAt)
      (fun y => (hdif y).deriv) x 0
    simpa using (sub_eq_iff_eq_add.mp he)

