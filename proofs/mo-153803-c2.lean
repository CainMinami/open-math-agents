import OMAStatements.S_mo_153803_c2

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_153803_c2

namespace HeatOrbit

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- 闭子空间中的连续路径，其积分仍在该子空间中。 -/
private theorem integral_pair (D : Submodule ℝ (H × H)) (hc : IsClosed (D : Set (H × H)))
    (f g : ℝ → H) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, 0 ≤ s → (f s, g s) ∈ D) (t : ℝ) (ht : 0 ≤ t) :
    ((∫ s in (0 : ℝ)..t, f s), ∫ s in (0 : ℝ)..t, g s) ∈ D := by
  let _ : IsClosed (D : Set (H × H)) := hc
  let w := fun s => (f s, g s)
  have hw : IntervalIntegrable w volume 0 t := (hf.prodMk hg).intervalIntegrable _ _
  have hi : (∫ s in (0 : ℝ)..t, w s) ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQL (∫ s in (0 : ℝ)..t, w s) = 0
    rw [← D.mkQL.intervalIntegral_comp_comm hw]
    have hz : EqOn (fun s => D.mkQL (w s)) (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      intro s hs
      exact (Submodule.Quotient.mk_eq_zero D).mpr (h s hs.1)
    rw [intervalIntegral.integral_congr hz]
    simp
  have he : (∫ s in (0 : ℝ)..t, w s) =
      ((∫ s in (0 : ℝ)..t, f s), ∫ s in (0 : ℝ)..t, g s) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ H H).intervalIntegral_comp_comm hw).symm
    · exact ((ContinuousLinearMap.snd ℝ H H).intervalIntegral_comp_comm hw).symm
  rwa [he] at hi

variable (P : ℝ → H →L[ℝ] H)
    (hp : Continuous (fun p : H × ℝ => P p.2 p.1))

include hp in
omit [CompleteSpace H] in
private theorem orbit_cont (x : H) : Continuous (fun t => P t x) :=
  hp.comp (continuous_const.prodMk continuous_id)

/-- 每个固定时段的积分算子都是有界线性算子。 -/
private noncomputable def primitive
    (h : Continuous (fun p : H × ℝ => P p.2 p.1)) (t : ℝ) : H →L[ℝ] H where
  toFun x := ∫ s in (0 : ℝ)..t, P s x
  map_add' x y := by
    simp only [map_add]
    exact intervalIntegral.integral_add ((orbit_cont P h x).intervalIntegrable _ _)
      ((orbit_cont P h y).intervalIntegrable _ _)
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, intervalIntegral.integral_smul]
  cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => P t x) h 0 t

variable (h0 : ∀ x, P 0 x = x)
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, P (s+t) x = P s (P t x))

include hp h0 in
private theorem at_zero (x : H) :
    HasDerivAt (fun t => primitive P hp t x) x 0 := by
  have h := orbit_cont P hp x
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 0)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  rw [h0] at hd
  exact hd

include hp h0 hm in
private theorem orbit_core {ι : Type} (F B : ι → H)
    (hd : Dense (Submodule.span ℝ (Set.range F) : Set H))
    (hw : ∀ q t, 0 ≤ t → P t (F q) - F q = ∫ s in (0 : ℝ)..t, P s (B q)) :
    closure (Submodule.span ℝ
      {z : H × H | ∃ (q : ι) (t : ℝ), 0 ≤ t ∧ z = (P t (F q), P t (B q))} :
        Set (H × H)) =
    {z | HasDerivWithinAt (fun t => P t z.1) z.2 (Ioi 0) 0} := by
  let S : Set (H × H) :=
    {z | ∃ (q : ι) (t : ℝ), 0 ≤ t ∧ z = (P t (F q), P t (B q))}
  let D := (Submodule.span ℝ S).topologicalClosure
  have hc : IsClosed (D : Set (H × H)) := Submodule.isClosed_topologicalClosure _
  let A := primitive P hp
  let J := fun t => P t - ContinuousLinearMap.id ℝ H
  -- 各个时刻的积分恒等式均给出闭线性约束，故对整个图闭包成立。
  have identity (t : ℝ) (ht : 0 ≤ t) (z : H × H) (hz : z ∈ D) :
      P t z.1 - z.1 = A t z.2 := by
    let R := (J t).comp (ContinuousLinearMap.fst ℝ H H) -
      (A t).comp (ContinuousLinearMap.snd ℝ H H)
    have hsub : Submodule.span ℝ S ≤ LinearMap.ker R.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, r, hr, rfl⟩
      change P t (P r (F q)) - P r (F q) - (∫ s in (0 : ℝ)..t, P s (P r (B q))) = 0
      apply sub_eq_zero.mpr
      rw [← hm t r ht hr, add_comm t r, hm r t hr ht, ← map_sub, hw q t ht,
        ← (P r).intervalIntegral_comp_comm ((orbit_cont P hp (B q)).intervalIntegrable 0 t)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro s hs
      exact (hm r s hr hs.1 _).symm.trans (by rw [add_comm, hm s r hs.1 hr])
    apply sub_eq_zero.mp
    exact closure_minimal (show (Submodule.span ℝ S : Set (H × H)) ⊆
      (LinearMap.ker R.toLinearMap : Set (H × H)) from hsub) R.isClosed_ker hz
  -- 对固定 t，先积分一条柱函数轨道，再用普通 L² 稠密性延拓。
  have integrated (t : ℝ) (ht : 0 ≤ t) (x : H) : (A t x, P t x - x) ∈ D := by
    let T := (A t).prod (J t)
    have hsub : Submodule.span ℝ (Set.range F) ≤ D.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q, rfl⟩
      change (A t (F q), P t (F q) - F q) ∈ D
      rw [hw q t ht]
      apply integral_pair D hc (fun s => P s (F q)) (fun s => P s (B q))
        (orbit_cont P hp _) (orbit_cont P hp _) _ t ht
      intro s hs
      exact (Submodule.span ℝ S).le_topologicalClosure
        (Submodule.subset_span ⟨q, s, hs, rfl⟩)
    exact closure_minimal (show (Submodule.span ℝ (Set.range F) : Set H) ⊆
      T ⁻¹' (D : Set (H × H)) from hsub) (hc.preimage T.continuous) (hd x)
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ hz
    change HasDerivWithinAt (fun t => P t x) y (Ioi 0) 0
    apply ((at_zero P hp h0 y).add_const x).hasDerivWithinAt.congr
    · intro t ht
      exact sub_eq_iff_eq_add.mp (identity t (le_of_lt ht) (x, y) hz)
    · exact sub_eq_iff_eq_add.mp (identity 0 le_rfl (x, y) hz)
  · rintro ⟨x, y⟩ hy
    change HasDerivWithinAt (fun t => P t x) y (Ioi 0) 0 at hy
    -- 对积分对取差商。两分量分别收敛于 x 和真实生成元的值 y。
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      ((at_zero P hp h0 x).hasDerivWithinAt.prodMk hy)
    apply hc.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_module]
    change (t - 0)⁻¹ • ((A t x, P t x) - (A 0 x, P 0 x)) ∈ D
    have ha : A 0 x = 0 := by
      change (∫ s in (0 : ℝ)..0, P s x) = 0
      simp
    rw [ha, h0, Prod.mk_sub_mk, sub_zero, sub_zero]
    exact D.smul_mem _ (integrated t (le_of_lt ht) x)

open scoped RealInnerProductSpace
noncomputable section

private abbrev Path := C(Interval, ℝ)
private abbrev Polys := ↥(polynomialFunctions (Icc (0 : ℝ) 1))
private def weight : Path := ⟨fun x => x.val * (1 - x.val)^2, by fun_prop⟩
private def inc : Path →L[ℝ] Lp ℝ 2 (volume : Measure Interval) :=
  ContinuousMap.toLp 2 volume ℝ

/-- 把多项式乘以在端点消失的权重，使之满足所有允许的边界条件。 -/
private def moment : Path →ₗ[ℝ] Polys →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u p => ⟪inc (u * weight), inc p.val⟫)
    (by intros; simp [add_mul, inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right])
    (by intros; simp [inner_smul_right])

private theorem moment_cont : Continuous (fun z : Path × Polys => moment z.1 z.2) := by
  change Continuous (fun z : Path × Polys => ⟪inc (z.1 * weight), inc z.2.val⟫)
  fun_prop

private theorem moment_separates (u : Path) (hu : u ≠ 0) : moment u ≠ 0 := by
  intro hz
  have ortho : ∀ p : Path, ⟪inc (u * weight), inc p⟫ = 0 := by
    intro p
    have hc : IsClosed {v : Path | ⟪inc (u * weight), inc v⟫ = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    refine closure_minimal (s := (polynomialFunctions (Icc (0 : ℝ) 1) : Set Path))
      ?_ hc (continuousMap_mem_polynomialFunctions_closure 0 1 p)
    intro v hv
    exact DFunLike.congr_fun hz (⟨v, hv⟩ : Polys)
  have he : inc (u * weight) = 0 := inner_self_eq_zero.mp (ortho _)
  have hw : ∀ᵐ x : Interval, u x * (x.val * (1 - x.val)^2) = 0 := by
    have h := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (u * weight)
    change ⇑(inc (u * weight)) =ᵐ[volume] ⇑(u * weight) at h
    rw [he] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 volume)
  let f := fun x : ℝ => u (projIcc 0 1 zero_le_one x)
  have hw' : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x * (x * (1-x)^2) = 0 := by
    rw [ae_restrict_iff_subtype measurableSet_Icc]
    simpa only [f, projIcc_val] using! hw
  have ha : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ => 0) := by
    filter_upwards [hw', ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with x hx hx0 hx1
    exact (mul_eq_zero.mp hx).resolve_right
      (mul_ne_zero hx0 (pow_ne_zero _ (sub_ne_zero.mpr hx1.symm)))
  have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one ha
    (u.continuous.comp continuous_projIcc).continuousOn continuousOn_const
  apply hu
  ext x
  simpa only [f, projIcc_val, ContinuousMap.zero_apply] using heq x.property

private theorem moment_test (a b : ℝ) (p : Polys) (θ : ℝ) :
    ∃ q : Test a b, ∀ u : State, cylinder q u = Real.cos (moment u.val p + θ) := by
  have hp := p.property
  rw [← SetLike.mem_coe, polynomialFunctions_coe] at hp
  obtain ⟨r, hr⟩ := hp
  let φ := fun x : ℝ => x * (1 - x)^2 * r.eval x
  have hd : deriv φ 1 = 0 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).mul
      (((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2)).mul (r.hasDerivAt 1)
    simpa [φ] using! h.deriv
  have hs : ContDiff ℝ 2 φ := by
    apply ContDiff.mul (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => x * (1 - x)^2))
    simpa only [Polynomial.coe_aeval_eq_eval] using! r.contDiff_aeval (𝕜 := ℝ) 2
  refine ⟨(⟨φ, hs, by simp [φ], by rw [hd]; simp [φ]⟩, θ), ?_⟩
  intro u
  change Real.cos (pairing u φ + θ) = Real.cos (⟪inc (u.val * weight), inc p.val⟫ + θ)
  congr 2
  rw [L2.inner_def, ← hr]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (u.val * weight),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume
      (Polynomial.toContinuousMapOnAlgHom (Icc (0 : ℝ) 1) r)] with x h₁ h₂
  unfold inc
  rw [h₁, h₂, Real.inner_apply]
  change u.val x * (x.val * (1 - x.val)^2 * r.eval x.val) =
    (u.val x * (x.val * (1 - x.val)^2)) * r.eval x.val
  ring

/-- 柱函数的积分确定任意有限测度。 -/
private theorem determine {a b : ℝ} (μ ν : Measure State) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : Test a b, ∫ u, cylinder q u ∂μ = ∫ u, cylinder q u ∂ν) : μ = ν := by
  let _ : MeasurableSpace Path := borel Path
  let _ : BorelSpace Path := ⟨rfl⟩
  have closed : IsClosed {v : Path | v origin = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have emb : MeasurableEmbedding (fun u : State => u.val) := by
    apply Topology.IsClosedEmbedding.measurableEmbedding
    exact closed.isClosedEmbedding_subtypeVal
  apply emb.map_injective
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    moment_separates moment_cont
  intro p
  let χ := BoundedContinuousFunction.char Real.continuous_probChar moment_cont p
  have he (θ : ℝ) : (∫ u, Real.cos (moment u.val p + θ) ∂μ) =
      ∫ u, Real.cos (moment u.val p + θ) ∂ν := by
    obtain ⟨q, hq⟩ := moment_test a b p θ
    simpa only [hq] using h q
  apply Complex.ext
  · refine (integral_re (χ.integrable _)).symm.trans (Eq.trans ?_ (integral_re (χ.integrable _)))
    rw [integral_map emb.measurable.aemeasurable (by fun_prop),
      integral_map emb.measurable.aemeasurable (by fun_prop)]
    change (∫ u, (Complex.exp ((moment u.val p : ℂ) * Complex.I)).re ∂μ) =
      ∫ u, (Complex.exp ((moment u.val p : ℂ) * Complex.I)).re ∂ν
    simpa only [Complex.exp_ofReal_mul_I_re, add_zero] using he 0
  · refine (integral_im (χ.integrable _)).symm.trans (Eq.trans ?_ (integral_im (χ.integrable _)))
    rw [integral_map emb.measurable.aemeasurable (by fun_prop),
      integral_map emb.measurable.aemeasurable (by fun_prop)]
    change (∫ u, (Complex.exp ((moment u.val p : ℂ) * Complex.I)).im ∂μ) =
      ∫ u, (Complex.exp ((moment u.val p : ℂ) * Complex.I)).im ∂ν
    simpa only [Complex.exp_ofReal_mul_I_im, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      using he (-(Real.pi / 2))

private theorem ordinary_density {a b : ℝ} {π : Measure State} [IsProbabilityMeasure π]
    (F : Test a b → Obs π) (hF : ∀ q, ⇑(F q) =ᵐ[π] cylinder q) :
    Dense (Submodule.span ℝ (Set.range F) : Set (Obs π)) := by
  let U := Submodule.span ℝ (Set.range F)
  suffices Uᗮ = ⊥ by
    have hu : U.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp
      (U.orthogonal_closure.trans this)
    intro x
    change x ∈ U.topologicalClosure
    rw [hu]
    trivial
  apply (Submodule.eq_bot_iff _).mpr
  intro g hg
  have hi := (Lp.memLp g).integrable (by norm_num)
  let f := fun x => max (g x) 0
  let k := fun x => max (-g x) 0
  have hf : Integrable f π := hi.pos_part
  have hk : Integrable k π := hi.neg_part
  have hfn (x) : 0 ≤ f x := le_max_right _ _
  have hkn (x) : 0 ≤ k x := le_max_right _ _
  have hfk (x) : f x - k x = g x := by unfold f k; grind
  let ρ := fun x => ENNReal.ofReal (f x)
  let σ := fun x => ENNReal.ofReal (k x)
  have hr : AEMeasurable ρ π := hf.aemeasurable.ennreal_ofReal
  have hs : AEMeasurable σ π := hk.aemeasurable.ennreal_ofReal
  have _ : IsFiniteMeasure (π.withDensity ρ) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hf.1 (.of_forall hfn)).mpr hf)
  have _ : IsFiniteMeasure (π.withDensity σ) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hk.1 (.of_forall hkn)).mpr hk)
  have he : π.withDensity ρ = π.withDensity σ := by
    apply determine (a := a) (b := b)
    intro q
    have hm : AEStronglyMeasurable (cylinder q) π :=
      (Lp.memLp (F q)).1.congr (hF q)
    have hb : ∀ᵐ x ∂π, ‖cylinder q x‖ ≤ 1 :=
      .of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have ho := (U.mem_orthogonal g).mp hg (F q) (Submodule.subset_span (mem_range_self q))
    rw [L2.inner_def] at ho
    rw [integral_withDensity_eq_integral_toReal_smul₀ hr (.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hs (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ρ, σ, ENNReal.toReal_ofReal (hfn _), ENNReal.toReal_ofReal (hkn _), smul_eq_mul]
    rw [← sub_eq_zero, ← integral_sub (hf.mul_bdd hm hb) (hk.mul_bdd hm hb)]
    refine Eq.trans (integral_congr_ae ?_) ho
    filter_upwards [hF q] with x hx
    rw [Real.inner_apply, hx, ← sub_mul, hfk, mul_comm]
  apply Lp.ext
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hr hs).mp he, Lp.coeFn_zero ℝ 2 π]
    with x hx hz
  have he' := congrArg ENNReal.toReal hx
  simp only [ρ, σ, ENNReal.toReal_ofReal (hfn _), ENNReal.toReal_ofReal (hkn _)] at he'
  rw [hz, ← hfk, he', sub_self]
  rfl

end
end HeatOrbit

theorem OMA.solution : type_of% @OMA.S_mo_153803_c2.main := by
  intro V hV hbound a b hbc π hπ P hP hint hcyl hkol F B hweak
  have hd := HeatOrbit.ordinary_density F (fun q => (hcyl q).coeFn_toLp)
  exact HeatOrbit.orbit_core P hP.2.2.1 hP.1 hP.2.1 F B hd hweak
