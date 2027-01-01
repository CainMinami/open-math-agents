import OMAStatements.S_mo_433945_c2
import Mathlib

/-!
# Proof for mo-433945-c2

The composed random cuts of the unit interval are almost surely weakly mixing in the sense of
Cesàro means of absolute correlation defects, for all pairs of Borel sets at once.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace

namespace OMA.S_mo_433945_c2.Pf

/-! ### A law of large numbers for bounded orthogonal variables -/

section Slln
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_bdd {f : Ω → ℝ} (hf : Measurable f) (K : ℝ) (h : ∀ ω, |f ω| ≤ K) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ h)

lemma second_moment (D : ℕ → Ω → ℝ) (K : ℝ) (hm : ∀ n, Measurable (D n))
    (hb : ∀ n ω, |D n ω| ≤ K) (ho : ∀ m n, m < n → ∫ ω, D m ω * D n ω ∂P = 0) (N : ℕ) :
    ∫ ω, (∑ n ∈ Finset.range N, D n ω) ^ 2 ∂P ≤ N * K ^ 2 := by
  have hK : ∀ ω : Ω, 0 ≤ K := fun ω => (abs_nonneg _).trans (hb 0 ω)
  have hSb : ∀ N ω, |∑ n ∈ Finset.range N, D n ω| ≤ N * K := by
    intro N ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => hb n ω).trans ?_
    simp
  have hSm : ∀ N, Measurable fun ω => ∑ n ∈ Finset.range N, D n ω := fun N =>
    Finset.measurable_sum _ fun n _ => hm n
  have hprod : ∀ m n, Integrable (fun ω => D m ω * D n ω) P := fun m n =>
    integrable_bdd ((hm m).mul (hm n)) (K * K) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hb m ω) (hb n ω) (abs_nonneg _) (hK ω)
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∀ ω, (∑ n ∈ Finset.range (N + 1), D n ω) ^ 2 =
        (∑ n ∈ Finset.range N, D n ω) ^ 2 +
          (2 * ∑ n ∈ Finset.range N, D n ω * D N ω + D N ω * D N ω) := by
      intro ω
      rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
    have i1 : Integrable (fun ω => (∑ n ∈ Finset.range N, D n ω) ^ 2) P :=
      integrable_bdd ((hSm N).pow_const 2) ((N * K) ^ 2) fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSb N ω) 2
    have i2 : Integrable (fun ω => 2 * ∑ n ∈ Finset.range N, D n ω * D N ω) P :=
      (integrable_finsetSum _ fun n _ => hprod n N).const_mul 2
    have i3 : Integrable (fun ω => 2 * ∑ n ∈ Finset.range N, D n ω * D N ω + D N ω * D N ω) P :=
      i2.add (hprod N N)
    simp_rw [e]
    rw [integral_add i1 i3, integral_add i2 (hprod N N),
      integral_const_mul, integral_finsetSum _ fun n _ => hprod n N,
      Finset.sum_eq_zero fun n hn => ho n N (Finset.mem_range.1 hn)]
    have h3 : ∫ ω, D N ω * D N ω ∂P ≤ K ^ 2 := by
      have : ∫ ω, D N ω * D N ω ∂P ≤ ∫ _, K ^ 2 ∂P := by
        refine integral_mono (hprod N N) (integrable_const _) fun ω => ?_
        have := sq_le_sq' (abs_le.1 (hb N ω)).1 (abs_le.1 (hb N ω)).2
        simpa [sq] using this
      simpa using this
    push_cast
    linarith

lemma slln (D : ℕ → Ω → ℝ) (K : ℝ) (hm : ∀ n, Measurable (D n))
    (hb : ∀ n ω, |D n ω| ≤ K) (ho : ∀ m n, m < n → ∫ ω, D m ω * D n ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, D n ω) / N) atTop (𝓝 0) := by
  have hSm : ∀ N, Measurable fun ω => ∑ n ∈ Finset.range N, D n ω := fun N =>
    Finset.measurable_sum _ fun n _ => hm n
  set A : ℕ → Ω → ℝ := fun j ω =>
    ((∑ n ∈ Finset.range ((j + 1) ^ 2), D n ω) / (((j + 1) ^ 2 : ℕ) : ℝ)) ^ 2 with hA
  have hAm : ∀ j, Measurable (A j) := fun j => ((hSm _).div_const _).pow_const 2
  have hA0 : ∀ j ω, 0 ≤ A j ω := fun j ω => sq_nonneg _
  have hAb : ∀ j ω, |A j ω| ≤ K ^ 2 := by
    intro j ω
    rw [abs_of_nonneg (hA0 j ω)]
    have hp : (0 : ℝ) < (((j + 1) ^ 2 : ℕ) : ℝ) := by positivity
    refine sq_le_sq' ?_ ?_
    · rw [le_div_iff₀ hp]
      have : ∑ n ∈ Finset.range ((j + 1) ^ 2), -K ≤ ∑ n ∈ Finset.range ((j + 1) ^ 2), D n ω :=
        Finset.sum_le_sum fun n _ => (abs_le.1 (hb n ω)).1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      linarith
    · rw [div_le_iff₀ hp]
      have : ∑ n ∈ Finset.range ((j + 1) ^ 2), D n ω ≤ ∑ n ∈ Finset.range ((j + 1) ^ 2), K :=
        Finset.sum_le_sum fun n _ => (abs_le.1 (hb n ω)).2
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      linarith
  have hAi : ∀ j, ∫ ω, A j ω ∂P ≤ K ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    have h1 := second_moment D K hm hb ho ((j + 1) ^ 2)
    simp only [hA, div_pow]
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    push_cast
    field_simp
  have hsum : ∫⁻ ω, ∑' j, ENNReal.ofReal (A j ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun j => (hAm j).ennreal_ofReal.aemeasurable]
    have h2 : Summable fun j : ℕ => K ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))).mul_left _
    refine ne_top_of_le_ne_top h2.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bdd (hAm j) _ (hAb j))
      (ae_of_all _ (hA0 j))]
    exact ENNReal.ofReal_le_ofReal (hAi j)
  have hmeas : Measurable fun ω => ∑' j, ENNReal.ofReal (A j ω) :=
    Measurable.tsum fun j => (hAm j).ennreal_ofReal
  filter_upwards [ae_lt_top hmeas hsum] with ω hω
  have h3 : Tendsto (fun j => A j ω) atTop (𝓝 0) := by
    have := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    simpa [Function.comp_def, ENNReal.toReal_ofReal (hA0 _ ω)] using h4
  have h5 : Tendsto (fun j : ℕ => (∑ n ∈ Finset.range ((j + 1) ^ 2), D n ω) /
      (((j + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp h3
    simpa [Function.comp_def, hA, Real.sqrt_sq_eq_abs] using this
  have h6 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (D i ω + K)) / (n : ℝ)) atTop (𝓝 K) := by
    refine tendsto_div_of_monotone_of_exists_subseq_tendsto_div _ K ?_ ?_
    · refine monotone_nat_of_le_succ fun n => ?_
      rw [Finset.sum_range_succ]
      have := (abs_le.1 (hb n ω)).1
      linarith
    · intro a ha
      refine ⟨fun j => (j + 1) ^ 2, ?_, ?_, ?_⟩
      · have t1 : Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
        have t2 : ((1 : ℝ) + 0) ^ 2 < a := by simpa using ha
        filter_upwards [t1.eventually (gt_mem_nhds t2)] with j hj
        have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have e : (((j + 1 + 1) ^ 2 : ℕ) : ℝ) =
            (1 + 1 / ((j : ℝ) + 1)) ^ 2 * (((j + 1) ^ 2 : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hj.le (by positivity)
      · exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
      · have := h5.add_const K
        rw [zero_add] at this
        refine this.congr fun j => ?_
        have hp : (((j + 1) ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  have h7 := h6.sub_const K
  rw [sub_self] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

end Slln

/-! ### Random products of isometries of a Hilbert space -/

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C]
  [BorelSpace C]

lemma integrable_orbit (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) (h : H) : Integrable (fun c => U c h) κ :=
  Integrable.of_bound (hU h).aestronglyMeasurable ‖h‖ (ae_of_all _ fun c => by simp)

/-- The averaged operator. -/
noncomputable def avg (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ c, U c h ∂κ
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (integrable_orbit κ U hU x) (integrable_orbit κ U hU y)
      map_smul' := fun r x => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul r _ } 1 fun h => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    refine (norm_integral_le_of_norm_le_const (C := ‖h‖) (ae_of_all _ fun c => by simp)).trans ?_
    simp

lemma avg_apply (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) (h : H) : avg κ U hU h = ∫ c, U c h ∂κ := rfl

lemma inner_avg (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) (h g : H) :
    ⟪avg κ U hU h, g⟫_ℝ = ∫ c, ⟪U c h, g⟫_ℝ ∂κ := by
  rw [avg_apply, real_inner_comm, ← integral_inner (integrable_orbit κ U hU h)]
  simp_rw [real_inner_comm]

lemma mem_closure_range (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) (F : H)
    (hF : ∀ k, (∀ᵐ c ∂κ, U c k = k) → ⟪k, F⟫_ℝ = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ h, ‖F - (h - avg κ U hU h)‖ < ε := by
  set R : Submodule ℝ H := LinearMap.range
    (ContinuousLinearMap.id ℝ H - avg κ U hU : H →L[ℝ] H).toLinearMap with hR
  have hmem : F ∈ Rᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    apply hF
    rw [Submodule.mem_orthogonal] at hk
    have h1 := hk (k - avg κ U hU k) ⟨k, rfl⟩
    rw [inner_sub_left, inner_avg, real_inner_self_eq_norm_sq] at h1
    have hi : Integrable (fun c => ⟪U c k, k⟫_ℝ) κ :=
      (integrable_orbit κ U hU k).inner_const k
    have h2 : ∀ c, ‖U c k - k‖ ^ 2 = 2 * ‖k‖ ^ 2 - 2 * ⟪U c k, k⟫_ℝ := by
      intro c
      rw [norm_sub_sq_real, LinearIsometry.norm_map]; ring
    have h3 : ∫ c, ‖U c k - k‖ ^ 2 ∂κ = 0 := by
      simp_rw [h2]
      rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const, probReal_univ,
        one_smul, integral_const_mul]
      linear_combination 2 * h1
    have h4 : Integrable (fun c => ‖U c k - k‖ ^ 2) κ := by
      simp_rw [h2]
      exact (integrable_const _).sub (hi.const_mul 2)
    rw [integral_eq_zero_iff_of_nonneg (fun c => sq_nonneg _) h4] at h3
    filter_upwards [h3] with c hc
    have : ‖U c k - k‖ = 0 := by simpa using hc
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨h, rfl⟩, hb⟩ := hmem ε hε
  exact ⟨h, by simpa [dist_eq_norm] using hb⟩

/-- The adjoint walk started at `G`. -/
def walk (U : C → H →ₗᵢ[ℝ] H) (G : H) (p : ℕ → C) : ℕ → H
  | 0 => G
  | n + 1 => U (p n) (walk U G p n)

lemma walk_norm (U : C → H →ₗᵢ[ℝ] H) (G : H) (p : ℕ → C) (n : ℕ) : ‖walk U G p n‖ = ‖G‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walk, ih]

lemma walk_congr (U : C → H →ₗᵢ[ℝ] H) (G : H) (p q : ℕ → C) (n : ℕ)
    (h : ∀ i < n, p i = q i) : walk U G p n = walk U G q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, ih fun i hi => h i (by omega), h n (by omega)]

lemma continuous_act (U : C → H →ₗᵢ[ℝ] H) (hU : ∀ h, Continuous fun c => U c h) :
    Continuous fun x : H × C => U x.2 x.1 :=
  continuous_prod_of_continuous_lipschitzWith (fun x : H × C => U x.2 x.1) 1
    (fun h => hU h) fun c => (U c).isometry.lipschitz

lemma walk_continuous (U : C → H →ₗᵢ[ℝ] H) (hU : ∀ h, Continuous fun c => U c h) (G : H)
    (n : ℕ) : Continuous fun p : ℕ → C => walk U G p n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_act U hU).comp (ih.prodMk (continuous_apply n))

lemma integral_indep {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → α} {X : Ω → β} (hW : Measurable W)
    (hX : Measurable X) (hi : IndepFun W X P) (Φ : α × β → ℝ) (hΦ : Measurable Φ) (K : ℝ)
    (hK : ∀ x, |Φ x| ≤ K) (h0 : ∀ a, ∫ b, Φ (a, b) ∂(P.map X) = 0) :
    ∫ ω, Φ (W ω, X ω) ∂P = 0 := by
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hX.aemeasurable).1 hi
  rw [← integral_map (φ := fun ω => (W ω, X ω)) (hW.prodMk hX).aemeasurable
    hΦ.aestronglyMeasurable, h1,
    integral_prod _ (Integrable.of_bound hΦ.aestronglyMeasurable K (ae_of_all _ hK))]
  simp [h0]

theorem cesaro_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : Measure C) [IsProbabilityMeasure κ] (U : C → H →ₗᵢ[ℝ] H)
    (hU : ∀ h, Continuous fun c => U c h) (st : C → C) (hst : Continuous st)
    (hadj : ∀ c h g, ⟪U c h, g⟫_ℝ = ⟪h, U (st c) g⟫_ℝ)
    (X : ℕ → Ω → C) (hX : ∀ n, Measurable (X n)) (hlaw : ∀ n, P.map (X n) = κ) (c₀ : C)
    (hind : ∀ n, IndepFun (fun ω i => if i < n then X i ω else c₀ : Ω → ℕ → C) (X n) P)
    (F G : H) (hF : ∀ k, (∀ᵐ c ∂κ, U c k = k) → ⟪k, F⟫_ℝ = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
      ⟪F, walk (fun c => U (st c)) G (fun i => X i ω) n⟫_ℝ) / N) atTop (𝓝 0) := by
  set V : C → H →ₗᵢ[ℝ] H := fun c => U (st c) with hV
  have hVc : ∀ h, Continuous fun c => V c h := fun h => (hU h).comp hst
  have key : ∀ h : H, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
      ⟪U (X n ω) h - avg κ U hU h, walk V G (fun i => X i ω) n⟫_ℝ) / N) atTop (𝓝 0) := by
    intro h
    set K : ℝ := (‖h‖ + ‖avg κ U hU h‖) * ‖G‖ with hK
    have bd : ∀ (c : C) (p : ℕ → C) n, |⟪U c h - avg κ U hU h, walk V G p n⟫_ℝ| ≤ K := by
      intro c p n
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [walk_norm]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      simp
    have hΨ : ∀ n, Continuous fun x : (ℕ → C) × C =>
        ⟪U x.2 h - avg κ U hU h, walk V G x.1 n⟫_ℝ := fun n =>
      (((hU h).comp continuous_snd).sub continuous_const).inner
        ((walk_continuous V hVc G n).comp continuous_fst)
    have hXp : Measurable fun ω => (fun i => X i ω : ℕ → C) := measurable_pi_lambda _ hX
    refine slln _ K (fun n => ?_) (fun n ω => bd _ _ _) ?_
    · exact (hΨ n).measurable.comp (hXp.prodMk (hX n))
    · intro m n hmn
      set past : Ω → ℕ → C := fun ω i => if i < n then X i ω else c₀ with hpast
      have hpm : Measurable past := measurable_pi_lambda _ fun i => by
        by_cases hi : i < n
        · simpa [hpast, hi] using hX i
        · simp [hpast, hi]
      have e1 : ∀ ω, X m ω = past ω m := fun ω => by simp [hpast, hmn]
      have e2 : ∀ ω, walk V G (fun i => X i ω) m = walk V G (past ω) m := fun ω =>
        walk_congr _ _ _ _ _ fun i hi => by simp [hpast, hi.trans hmn]
      have e3 : ∀ ω, walk V G (fun i => X i ω) n = walk V G (past ω) n := fun ω =>
        walk_congr _ _ _ _ _ fun i hi => by simp [hpast, hi]
      simp_rw [e2, e3, e1 _]
      have hK0 : ∀ c : C, 0 ≤ K := fun c => (abs_nonneg _).trans (bd c (fun _ => c₀) 0)
      refine integral_indep hpm (hX n) (hind n) (fun x : (ℕ → C) × C =>
        ⟪U (x.1 m) h - avg κ U hU h, walk V G x.1 m⟫_ℝ *
          ⟪U x.2 h - avg κ U hU h, walk V G x.1 n⟫_ℝ) ?_ (K * K) ?_ ?_
      · exact (((hΨ m).comp (continuous_fst.prodMk
          ((continuous_apply m).comp continuous_fst))).mul (hΨ n)).measurable
      · intro x
        rw [abs_mul]
        exact mul_le_mul (bd _ _ _) (bd _ _ _) (abs_nonneg _) (hK0 c₀)
      · intro p
        simp only
        rw [integral_const_mul, hlaw n]
        simp_rw [inner_sub_left]
        rw [integral_sub ((integrable_orbit κ U hU h).inner_const _) (integrable_const _),
          ← inner_avg κ U hU]
        simp
  choose h hh using fun j : ℕ => mem_closure_range κ U hU F hF (1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 fun j => key (h j)] with ω hω
  set g : ℕ → H := walk V G (fun i => X i ω) with hg
  have hgn : ∀ n, ‖g n‖ = ‖G‖ := walk_norm _ _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 / ((j : ℝ) + 1) * ‖G‖ < ε / 3 := by
    have : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) * ‖G‖) atTop (𝓝 (0 * ‖G‖)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at this
    exact (this.eventually (gt_mem_nhds (by positivity))).exists
  have t1 := (hω j).eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity))
  have t2 : Tendsto (fun N : ℕ => 2 * ‖h j‖ * ‖G‖ / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (t1.and ((t2.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).and
      (eventually_gt_atTop 0)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hN₀ N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast a3
  rw [Real.dist_0_eq_abs] at a1
  rw [Real.dist_0_eq_abs]
  have step : ∀ n, ⟪F, g n⟫_ℝ = ⟪F - (h j - avg κ U hU (h j)), g n⟫_ℝ +
      (⟪h j, g n⟫_ℝ - ⟪h j, g (n + 1)⟫_ℝ) +
      ⟪U (X n ω) (h j) - avg κ U hU (h j), g n⟫_ℝ := by
    intro n
    have : ⟪h j, g (n + 1)⟫_ℝ = ⟪U (X n ω) (h j), g n⟫_ℝ := by
      rw [hadj]; rfl
    rw [this]
    simp only [inner_sub_left]
    ring
  have e : ∑ n ∈ Finset.range N, ⟪F, g n⟫_ℝ =
      ∑ n ∈ Finset.range N, ⟪F - (h j - avg κ U hU (h j)), g n⟫_ℝ +
      (⟪h j, g 0⟫_ℝ - ⟪h j, g N⟫_ℝ) +
      ∑ n ∈ Finset.range N, ⟪U (X n ω) (h j) - avg κ U hU (h j), g n⟫_ℝ := by
    rw [← Finset.sum_range_sub' (fun n => ⟪h j, g n⟫_ℝ) N, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => step n
  have b1 : |∑ n ∈ Finset.range N, ⟪F - (h j - avg κ U hU (h j)), g n⟫_ℝ| ≤
      N * (1 / ((j : ℝ) + 1) * ‖G‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hh j).le (norm_nonneg _))).trans ?_
    simp [hgn]
  have b2 : |⟪h j, g 0⟫_ℝ - ⟪h j, g N⟫_ℝ| ≤ 2 * ‖h j‖ * ‖G‖ := by
    have c1 := abs_real_inner_le_norm (h j) (g 0)
    have c2 := abs_real_inner_le_norm (h j) (g N)
    rw [hgn] at c1 c2
    have := abs_sub (⟪h j, g 0⟫_ℝ) (⟪h j, g N⟫_ℝ)
    linarith
  rw [e, add_div, add_div]
  have b1' : |(∑ n ∈ Finset.range N, ⟪F - (h j - avg κ U hU (h j)), g n⟫_ℝ) / (N : ℝ)| < ε / 3 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hNp]
    refine b1.trans_lt ?_
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right hj hNp
  have b2' : |(⟪h j, g 0⟫_ℝ - ⟪h j, g N⟫_ℝ) / (N : ℝ)| < ε / 3 := by
    rw [abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right b2 hNp.le).trans_lt a2
  have := abs_add_three ((∑ n ∈ Finset.range N, ⟪F - (h j - avg κ U hU (h j)), g n⟫_ℝ) / (N : ℝ))
    ((⟪h j, g 0⟫_ℝ - ⟪h j, g N⟫_ℝ) / (N : ℝ))
    ((∑ n ∈ Finset.range N, ⟪U (X n ω) (h j) - avg κ U hU (h j), g n⟫_ℝ) / (N : ℝ))
  linarith

end Abstract

/-! ### One cut -/

section Cut

lemma shuffle_mapsTo {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    shuffle a b x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold shuffle
  split_ifs <;> constructor <;> linarith

lemma shuffle_measurable (a b : ℝ) : Measurable (shuffle a b) := by
  unfold shuffle
  refine Measurable.ite measurableSet_Iio (by fun_prop) ?_
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_id

lemma shuffle_preserving {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    MeasurePreserving (shuffle a b) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨shuffle_measurable a b, ?_⟩
  ext A hA
  rw [Measure.map_apply (shuffle_measurable a b) hA,
    Measure.restrict_apply (shuffle_measurable a b hA), Measure.restrict_apply hA]
  have hsplit : ∀ S : Set ℝ, MeasurableSet S → ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      volume (S ∩ Icc (0 : ℝ) 1) =
        volume (S ∩ Ico 0 c) + volume (S ∩ Ico c d) + volume (S ∩ Ico d 1) := by
    intro S hS c d hc hcd hd
    have e0 : volume (S ∩ Icc (0 : ℝ) 1) = volume (S ∩ Ico (0 : ℝ) 1) :=
      measure_congr ((ae_eq_refl S).inter Ico_ae_eq_Icc.symm)
    have e1 : S ∩ Ico (0 : ℝ) 1 = (S ∩ Ico 0 c ∪ S ∩ Ico c d) ∪ S ∩ Ico d 1 := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left, Ico_union_Ico_eq_Ico hc hcd,
        Ico_union_Ico_eq_Ico (hc.trans hcd) hd]
    rw [e0, e1, measure_union _ (hS.inter measurableSet_Ico),
      measure_union _ (hS.inter measurableSet_Ico)]
    · rw [Set.disjoint_left]
      rintro x ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
      linarith
    · rw [Set.disjoint_left]
      rintro x (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) ⟨_, h3, h4⟩ <;> linarith
  have tr : ∀ (t c d : ℝ), volume ((fun x => x + t) ⁻¹' (A ∩ Ico (c + t) (d + t))) =
      volume (A ∩ Ico (c + t) (d + t)) := fun t c d => measure_preimage_add_right _ _ _
  rw [hsplit _ (shuffle_measurable a b hA) a b ha hab hb,
    hsplit A hA (b - a) b (by linarith) (by linarith) hb]
  have p1 : volume (shuffle a b ⁻¹' A ∩ Ico 0 a) = volume (A ∩ Ico (b - a) b) := by
    have := tr (b - a) 0 a
    rw [zero_add, show a + (b - a) = b by ring] at this
    rw [← this]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [shuffle, if_pos h3] at h1
      exact ⟨by convert h1 using 1; ring, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : x < a := by linarith
      rw [shuffle, if_pos h4]
      exact ⟨by convert h1 using 1; ring, by linarith, by linarith⟩
  have p2 : volume (shuffle a b ⁻¹' A ∩ Ico a b) = volume (A ∩ Ico 0 (b - a)) := by
    have := tr (-a) a b
    rw [show a + -a = 0 by ring, show b + -a = b - a by ring] at this
    rw [← this]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [shuffle, if_neg (not_lt.2 h2), if_pos h3.le] at h1
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : a ≤ x := by linarith
      have h5 : x < b := by linarith
      rw [shuffle, if_neg (not_lt.2 h4), if_pos h5.le]
      exact ⟨h1, by linarith, by linarith⟩
  have p3 : volume (shuffle a b ⁻¹' A ∩ Ico b 1) = volume (A ∩ Ico b 1) := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by simp [ae_iff]
    refine measure_congr ?_
    filter_upwards [hae] with x hx
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : b < x := lt_of_le_of_ne h2 (Ne.symm hx)
      rw [mem_preimage, shuffle, if_neg (by linarith), if_neg (by linarith)] at h1
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : b < x := lt_of_le_of_ne h2 (Ne.symm hx)
      refine ⟨?_, h2, h3⟩
      rw [mem_preimage, shuffle, if_neg (by linarith), if_neg (by linarith)]
      exact h1
  rw [p1, p2, p3]
  ring

/-- Reversing a cut with the same right end undoes it, away from three points. -/
lemma shuffle_shuffle {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hxb : x ≠ b) :
    shuffle (b - a) b (shuffle a b x) = x := by
  unfold shuffle
  rcases lt_or_ge x a with h | h
  · rw [if_pos h, if_neg (by linarith), if_pos (by linarith)]; ring
  · rw [if_neg (not_lt.2 h)]
    rcases lt_or_gt_of_ne hxb with h' | h'
    · rw [if_pos h'.le, if_pos (by linarith)]; ring
    · rw [if_neg (not_le.2 h'), if_neg (by linarith : ¬ x < b - a), if_neg (not_le.2 h')]

lemma shuffle_left {a b s u x : ℝ} (hs : 0 ≤ s) (hsa : s + u ≤ a) (hab : a ≤ b) (hxb : x ≠ b) :
    x ∈ Ico s (s + u) ↔ shuffle a b x ∈ Ico (s + b - a) (s + b - a + u) := by
  unfold shuffle
  simp only [mem_Ico]
  split_ifs with h1 h2
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · have := lt_of_le_of_ne h2 hxb
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma shuffle_mid {a b s u x : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) (hsa : s + u ≤ b) (hx : 0 ≤ x) (hxb : x ≠ b) :
    x ∈ Ico s (s + u) ↔ shuffle a b x ∈ Ico (s - a) (s - a + u) := by
  unfold shuffle
  simp only [mem_Ico]
  split_ifs with h1 h2
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma shuffle_right {a b s u x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : b ≤ s) (hxb : x ≠ b) :
    x ∈ Ico s (s + u) ↔ shuffle a b x ∈ Ico s (s + u) := by
  unfold shuffle
  simp only [mem_Ico]
  split_ifs with h1 h2
  · constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · have := lt_of_le_of_ne h2 hxb
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  · rfl

end Cut

/-! ### Cuts of the unit interval, parametrised by the square -/

section Deck

/-- The unit square, used both for pairs of cards and for the two ends of a cut. -/
abbrev Sq : Type := unitInterval × unitInterval

noncomputable def lo (c : Sq) : ℝ := min (c.1 : ℝ) c.2
noncomputable def hi (c : Sq) : ℝ := max (c.1 : ℝ) c.2

lemma lo_nonneg (c : Sq) : 0 ≤ lo c := le_min c.1.2.1 c.2.2.1
lemma hi_le (c : Sq) : hi c ≤ 1 := max_le c.1.2.2 c.2.2.2
lemma lo_le_hi (c : Sq) : lo c ≤ hi c := min_le_max
lemma lo_cont : Continuous lo := by unfold lo; fun_prop
lemma hi_cont : Continuous hi := by unfold hi; fun_prop

/-- The cut as a map of the unit interval. -/
noncomputable def tau (c : Sq) (x : unitInterval) : unitInterval :=
  ⟨shuffle (lo c) (hi c) x, shuffle_mapsTo (lo_nonneg c) (lo_le_hi c) (hi_le c) x.2⟩

lemma tau_measurable (c : Sq) : Measurable (tau c) :=
  ((shuffle_measurable _ _).comp measurable_subtype_coe).subtype_mk

lemma map_val : (volume : Measure unitInterval).map Subtype.val =
    (volume : Measure ℝ).restrict (Icc 0 1) :=
  (measurePreserving_subtype_coe measurableSet_Icc).map_eq

lemma tau_preserving (c : Sq) : MeasurePreserving (tau c) volume volume := by
  refine ⟨tau_measurable c, ?_⟩
  have he : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [← he.comap_map (Measure.map (tau c) volume),
    ← he.comap_map (volume : Measure unitInterval)]
  congr 1
  rw [Measure.map_map measurable_subtype_coe (tau_measurable c)]
  have e : (Subtype.val ∘ tau c : unitInterval → ℝ) = shuffle (lo c) (hi c) ∘ Subtype.val := rfl
  rw [he.comap_map, e, ← Measure.map_map (shuffle_measurable _ _) measurable_subtype_coe, map_val,
    (shuffle_preserving (lo_nonneg c) (lo_le_hi c) (hi_le c)).map_eq]

/-- The same cut acting on two cards. -/
noncomputable def tau2 (c : Sq) : Sq → Sq := Prod.map (tau c) (tau c)

lemma tau2_preserving (c : Sq) : MeasurePreserving (tau2 c) volume volume :=
  (tau_preserving c).prod (tau_preserving c)

/-- The reversed cut. -/
noncomputable def rev (c : Sq) : Sq :=
  (⟨hi c - lo c, by linarith [lo_le_hi c], by linarith [lo_nonneg c, hi_le c]⟩,
    ⟨hi c, by linarith [lo_nonneg c, lo_le_hi c], hi_le c⟩)

lemma rev_cont : Continuous rev :=
  ((hi_cont.sub lo_cont).subtype_mk _).prodMk (hi_cont.subtype_mk _)

lemma lo_rev (c : Sq) : lo (rev c) = hi c - lo c :=
  min_eq_left (by simpa [rev] using lo_nonneg c)
lemma hi_rev (c : Sq) : hi (rev c) = hi c :=
  max_eq_right (by simpa [rev] using lo_nonneg c)

lemma ae_ne (r : ℝ) : ∀ᵐ x : unitInterval, (x : ℝ) ≠ r := by
  have h : ∀ᵐ x ∂((volume : Measure unitInterval).map Subtype.val), x ≠ r := by
    rw [map_val]
    exact ae_restrict_of_ae (by simp [ae_iff])
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h

lemma ae_ne2 (r : ℝ) : ∀ᵐ x : Sq, (x.1 : ℝ) ≠ r ∧ (x.2 : ℝ) ≠ r :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_ne r)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_ne r))

lemma tau_rev (c : Sq) (x : unitInterval) (hx : (x : ℝ) ≠ hi c) : tau (rev c) (tau c x) = x := by
  apply Subtype.ext
  change shuffle (lo (rev c)) (hi (rev c)) (shuffle (lo c) (hi c) x) = x
  rw [lo_rev, hi_rev]
  exact shuffle_shuffle (lo_nonneg c) (lo_le_hi c) x.2.1 hx

lemma shuffle_continuousAt (c₀ : Sq) (x : ℝ) (h1 : x ≠ lo c₀) (h2 : x ≠ hi c₀) :
    ContinuousAt (fun c => shuffle (lo c) (hi c) x) c₀ := by
  have hl := lo_cont.continuousAt (x := c₀)
  have hh := hi_cont.continuousAt (x := c₀)
  rcases lt_or_gt_of_ne h1 with h | h
  · have : (fun c => x + hi c - lo c) =ᶠ[𝓝 c₀] fun c => shuffle (lo c) (hi c) x := by
      filter_upwards [hl.eventually (lt_mem_nhds h)] with c hc
      rw [shuffle, if_pos hc]
    exact ((continuousAt_const.add hh).sub hl).congr this
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · have : (fun c => x - lo c) =ᶠ[𝓝 c₀] fun c => shuffle (lo c) (hi c) x := by
        filter_upwards [hl.eventually (gt_mem_nhds h), hh.eventually (lt_mem_nhds h')] with c hc hc'
        rw [shuffle, if_neg (not_lt.2 (le_of_lt hc)), if_pos (le_of_lt hc')]
      exact (continuousAt_const.sub hl).congr this
    · have : (fun _ => x) =ᶠ[𝓝 c₀] fun c => shuffle (lo c) (hi c) x := by
        filter_upwards [hl.eventually (gt_mem_nhds h), hh.eventually (gt_mem_nhds h')] with c hc hc'
        rw [shuffle, if_neg (not_lt.2 (le_of_lt hc)), if_neg (not_le.2 hc')]
      exact continuousAt_const.congr this

lemma tau2_continuousAt (c₀ : Sq) :
    ∀ᵐ x : Sq, ContinuousAt (fun c => tau2 c x) c₀ := by
  filter_upwards [ae_ne2 (lo c₀), ae_ne2 (hi c₀)] with x h1 h2
  exact ((continuousAt_subtype_mk_iff x.1 h1.1 h2.1)).prodMk
    (continuousAt_subtype_mk_iff x.2 h1.2 h2.2)
where
  continuousAt_subtype_mk_iff (x : unitInterval) (h1 : (x : ℝ) ≠ lo c₀) (h2 : (x : ℝ) ≠ hi c₀) :
      ContinuousAt (fun c => tau c x) c₀ :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 (shuffle_continuousAt c₀ x h1 h2)

end Deck

/-! ### The cuts as isometries of the space of square integrable functions of two cards -/

section Oper

lemma inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

lemma norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp_rw [sq]

/-- Composition with a cut on functions of two cards. -/
noncomputable def U (c : Sq) : Lp ℝ 2 (volume : Measure Sq) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure Sq) :=
  Lp.compMeasurePreservingₗᵢ ℝ (tau2 c) (tau2_preserving c)

lemma U_coe (c : Sq) (h : Lp ℝ 2 (volume : Measure Sq)) :
    ⇑(U c h) =ᵐ[volume] fun x => h (tau2 c x) :=
  Lp.coeFn_compMeasurePreserving h (tau2_preserving c)

/-- A continuous function as an element of `L²`. -/
noncomputable def emb {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] (μ : Measure α) [IsFiniteMeasure μ] (f : C(α, ℝ)) :
    Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ f

lemma emb_coe {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] (μ : Measure α) [IsFiniteMeasure μ] (f : C(α, ℝ)) :
    ⇑(emb μ f) =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp μ f

lemma U_emb_continuous (f : C(Sq, ℝ)) : Continuous fun c => U c (emb volume f) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  have hU : ∀ c, ⇑(U c (emb volume f)) =ᵐ[volume] fun x => f (tau2 c x) := fun c =>
    (U_coe c _).trans ((tau2_preserving c).quasiMeasurePreserving.ae (emb_coe volume f))
  have hn : ∀ c, ‖U c (emb volume f) - U c₀ (emb volume f)‖ ^ 2 =
      ∫ x, (f (tau2 c x) - f (tau2 c₀ x)) ^ 2 := by
    intro c
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U c (emb volume f)) (U c₀ (emb volume f)), hU c, hU c₀]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hlim : Tendsto (fun c => ∫ x, (f (tau2 c x) - f (tau2 c₀ x)) ^ 2) (𝓝 c₀)
      (𝓝 (∫ _ : Sq, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * ‖f‖) ^ 2) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun c => ?_
      exact (((f.continuous.measurable.comp (tau2_preserving c).measurable).sub
        (f.continuous.measurable.comp (tau2_preserving c₀).measurable)).pow_const 2).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ae_of_all _ fun x => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans ?_
      linarith [f.norm_coe_le_norm (tau2 c x), f.norm_coe_le_norm (tau2 c₀ x)]
    · filter_upwards [tau2_continuousAt c₀] with x hx
      have h1 : Tendsto (fun c => f (tau2 c x)) (𝓝 c₀) (𝓝 (f (tau2 c₀ x))) :=
        (f.continuous.tendsto _).comp hx
      simpa using (h1.sub_const (f (tau2 c₀ x))).pow 2
  rw [integral_zero] at hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at this
  refine this.congr fun c => ?_
  rw [Function.comp_apply, ← hn, Real.sqrt_sq (norm_nonneg _)]

lemma U_continuous (h : Lp ℝ 2 (volume : Measure Sq)) : Continuous fun c => U c h := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨f, hf⟩ := (ContinuousMap.toLp_denseRange (p := 2) (E := ℝ) (𝕜 := ℝ)
    (μ := (volume : Measure Sq)) (by norm_num)).exists_dist_lt h hε
  refine ⟨fun c => U c (emb volume f), U_emb_continuous f, fun c => hεu ?_⟩
  rw [(U c).isometry.dist_eq]
  exact hf

lemma U_adjoint (c : Sq) (h g : Lp ℝ 2 (volume : Measure Sq)) :
    ⟪U c h, g⟫_ℝ = ⟪h, U (rev c) g⟫_ℝ := by
  have e : U c (U (rev c) g) = g := by
    apply Lp.ext
    filter_upwards [U_coe c (U (rev c) g),
      (tau2_preserving c).quasiMeasurePreserving.ae (U_coe (rev c) g), ae_ne2 (hi c)]
      with x h1 h2 h3
    rw [h1, h2]
    congr 1
    exact Prod.ext (tau_rev c x.1 h3.1) (tau_rev c x.2 h3.2)
  conv_lhs => rw [← e]
  exact (U c).inner_map_map _ _

end Oper

/-! ### A function of two cards that every cut preserves is constant -/

section Invariant

/-- A block of cards. -/
def blk (s u : ℝ) : Set unitInterval := Subtype.val ⁻¹' Ico s (s + u)

lemma blk_measurable (s u : ℝ) : MeasurableSet (blk s u) :=
  measurable_subtype_coe measurableSet_Ico

lemma blk_volume {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hsu : s + u ≤ 1) :
    (volume : Measure unitInterval).real (blk s u) = u := by
  have hsub : Ico s (s + u) ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hs.trans hx.1, hx.2.le.trans hsu⟩
  have h : (volume : Measure unitInterval) (blk s u) = ENNReal.ofReal u := by
    rw [blk, ← Measure.map_apply measurable_subtype_coe measurableSet_Ico, map_val,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.2 hsub, Real.volume_Ico]
    congr 1; ring
  rw [Measure.real, h, ENNReal.toReal_ofReal hu]

lemma exists_cut {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ c : Sq, lo c = a ∧ hi c = b := by
  let x : unitInterval := ⟨a, ha, hab.trans hb⟩
  let y : unitInterval := ⟨b, ha.trans hab, hb⟩
  exact ⟨(x, y), min_eq_left hab, max_eq_right hab⟩

variable {h : Sq → ℝ}

lemma move (hm : AEStronglyMeasurable h volume) (c : Sq)
    (hc : (fun x => h (tau2 c x)) =ᵐ[volume] h) {s t s' t' u : ℝ}
    (hs : ∀ᵐ x : unitInterval, x ∈ blk s u ↔ tau c x ∈ blk s' u)
    (ht : ∀ᵐ x : unitInterval, x ∈ blk t u ↔ tau c x ∈ blk t' u) :
    ∫ x in blk s u ×ˢ blk t u, h x = ∫ x in blk s' u ×ˢ blk t' u, h x := by
  have hp := tau2_preserving c
  have h1 : ∫ x in blk s' u ×ˢ blk t' u, h x =
      ∫ x in tau2 c ⁻¹' (blk s' u ×ˢ blk t' u), h (tau2 c x) := by
    have := setIntegral_map (μ := (volume : Measure Sq)) (g := tau2 c) (f := h)
      ((blk_measurable s' u).prod (blk_measurable t' u)) (by rwa [hp.map_eq])
      hp.measurable.aemeasurable
    rwa [hp.map_eq] at this
  rw [h1, integral_congr_ae (ae_restrict_of_ae hc)]
  refine setIntegral_congr_set ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae ht] with x h2 h3
  exact propext (and_congr h2 h3)

/-- All ordered pairs of disjoint blocks of the same length carry the same integral. -/
lemma block_const (hm : AEStronglyMeasurable h volume)
    (hc : ∀ c, (fun x => h (tau2 c x)) =ᵐ[volume] h) {u : ℝ} (hu : 0 ≤ u) (hu1 : u + u ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hs1 : s + u ≤ 1) (ht : 0 ≤ t) (ht1 : t + u ≤ 1)
    (hst : s + u ≤ t ∨ t + u ≤ s) :
    ∫ x in blk s u ×ˢ blk t u, h x = ∫ x in blk 0 u ×ˢ blk u u, h x := by
  have L : ∀ (c : Sq) (r r' : ℝ), 0 ≤ r → r + u ≤ lo c → r' = r + hi c - lo c →
      ∀ᵐ x : unitInterval, x ∈ blk r u ↔ tau c x ∈ blk r' u := by
    rintro c r _ h0 h1 rfl
    filter_upwards [ae_ne (hi c)] with x hx
    exact shuffle_left h0 h1 (lo_le_hi c) hx
  have M : ∀ (c : Sq) (r r' : ℝ), lo c ≤ r → r + u ≤ hi c → r' = r - lo c →
      ∀ᵐ x : unitInterval, x ∈ blk r u ↔ tau c x ∈ blk r' u := by
    rintro c r _ h0 h1 rfl
    filter_upwards [ae_ne (hi c)] with x hx
    exact shuffle_mid (lo_nonneg c) h0 h1 x.2.1 hx
  have R : ∀ (c : Sq) (r : ℝ), hi c ≤ r →
      ∀ᵐ x : unitInterval, x ∈ blk r u ↔ tau c x ∈ blk r u := by
    intro c r h0
    filter_upwards [ae_ne (hi c)] with x hx
    exact shuffle_right (lo_nonneg c) (lo_le_hi c) h0 hx
  rcases hst with hst | hst
  · obtain ⟨c, c1, c2⟩ := exists_cut (add_nonneg hs hu) hst (by linarith)
    obtain ⟨d, d1, d2⟩ := exists_cut (a := t - u) (b := 1) (by linarith) (by linarith) le_rfl
    rw [move hm c (hc c) (L c s (t - u) hs c1.ge (by rw [c1, c2]; ring)) (R c t c2.le),
      move hm d (hc d) (M d (t - u) 0 d1.le (by linarith) (by rw [d1]; ring))
        (M d t u (by linarith) (by linarith) (by rw [d1]; ring))]
  · obtain ⟨c, c1, c2⟩ := exists_cut (add_nonneg ht hu) hst (by linarith)
    obtain ⟨d, d1, d2⟩ := exists_cut (a := s - u) (b := 1) (by linarith) (by linarith) le_rfl
    obtain ⟨e, e1, e2⟩ := exists_cut (a := u) (b := u + u) hu (by linarith) hu1
    rw [move hm c (hc c) (R c s c2.le) (L c t (s - u) ht c1.ge (by rw [c1, c2]; ring)),
      move hm d (hc d) (M d s u (by linarith) (by linarith) (by rw [d1]; ring))
        (M d (s - u) 0 d1.le (by linarith) (by rw [d1]; ring)),
      move hm e (hc e) (M e u 0 e1.le (by linarith) (by rw [e1]; ring))
        (L e 0 u le_rfl (by linarith) (by rw [e1, e2]; ring))]

/-- Cells of the grid with `N` rows and `N` columns. -/
def cell (N : ℕ) (p : ℕ × ℕ) : Set Sq :=
  blk ((p.1 : ℝ) / N) (1 / N) ×ˢ blk ((p.2 : ℝ) / N) (1 / N)

lemma cell_measurable (N : ℕ) (p : ℕ × ℕ) : MeasurableSet (cell N p) :=
  (blk_measurable _ _).prod (blk_measurable _ _)

lemma idx_le {N i : ℕ} (hN : 0 < N) (hi : i < N) : (i : ℝ) / N + 1 / N ≤ 1 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← add_div, div_le_one this]
  exact_mod_cast hi

lemma cell_volume {N : ℕ} (hN : 0 < N) {p : ℕ × ℕ} (h1 : p.1 < N) (h2 : p.2 < N) :
    (volume : Measure Sq).real (cell N p) = 1 / N * (1 / N) := by
  rw [cell, Measure.volume_eq_prod, measureReal_prod_prod,
    blk_volume (by positivity) (by positivity) (idx_le hN h1),
    blk_volume (by positivity) (by positivity) (idx_le hN h2)]

lemma mem_blk_iff {N : ℕ} (hN : 0 < N) (i : ℕ) (x : unitInterval) :
    x ∈ blk ((i : ℝ) / N) (1 / N) ↔ ⌊(N : ℝ) * x⌋₊ = i := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_eq_iff (mul_nonneg hp.le x.2.1), blk, mem_preimage, mem_Ico, ← add_div,
    div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm]

lemma cell_disjoint {N : ℕ} (hN : 0 < N) (S : Set (ℕ × ℕ)) :
    S.Pairwise (Function.onFun Disjoint (cell N)) := by
  intro p _ q _ hpq
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rw [mem_blk_iff hN] at h1 h2 h3 h4
  exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))

lemma cell_cover {N : ℕ} (hN : 0 < N) :
    (⋃ p ∈ Finset.range N ×ˢ Finset.range N, cell N p) =ᵐ[volume] (univ : Set Sq) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ y : unitInterval, (y : ℝ) ≠ 1 → ⌊(N : ℝ) * y⌋₊ < N := by
    intro y hy
    rw [Nat.floor_lt (mul_nonneg hp.le y.2.1)]
    have := lt_of_le_of_ne y.2.2 hy
    nlinarith
  filter_upwards [ae_ne2 1] with x hx
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  change x ∈ ⋃ p ∈ Finset.range N ×ˢ Finset.range N, cell N p
  simp only [mem_iUnion]
  exact ⟨(⌊(N : ℝ) * x.1⌋₊, ⌊(N : ℝ) * x.2⌋₊), by simpa using ⟨key _ hx.1, key _ hx.2⟩,
    (mem_blk_iff hN _ _).2 rfl, (mem_blk_iff hN _ _).2 rfl⟩

lemma sum_cells {N : ℕ} (hN : 0 < N) {f : Sq → ℝ} (hf : Integrable f volume) :
    ∑ p ∈ Finset.range N ×ˢ Finset.range N, ∫ x in cell N p, f x = ∫ x, f x := by
  rw [← integral_biUnion_finset _ (fun p _ => cell_measurable N p) (cell_disjoint hN _)
    (fun p _ => hf.integrableOn), setIntegral_congr_set (cell_cover hN), setIntegral_univ]

/-- The diagonal cells. -/
def diagCells (N : ℕ) : Set Sq := ⋃ i ∈ Finset.range N, cell N (i, i)

lemma diag_volume {N : ℕ} (hN : 0 < N) :
    (volume : Measure Sq) (diagCells N) ≤ ENNReal.ofReal (1 / N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  refine (measure_biUnion_finset_le _ _).trans ?_
  have : ∀ i ∈ Finset.range N, (volume : Measure Sq) (cell N (i, i)) =
      ENNReal.ofReal (1 / N * (1 / N)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [← cell_volume hN (p := (i, i)) hi' hi', ofReal_measureReal]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp.le]
  refine le_of_eq (congrArg _ ?_)
  field_simp

lemma invariant_bound (hi : Integrable h volume) (hc : ∀ c, (fun x => h (tau2 c x)) =ᵐ[volume] h)
    (F : C(Sq, ℝ)) (hF : ∫ x, F x = 0) {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hosc : ∀ x y : Sq, dist x y ≤ 1 / N → |F x - F y| ≤ ε)
    (hd : ∫ x in diagCells N, |h x| ≤ ε) (hNε : 1 / (N : ℝ) ≤ ε) :
    |∫ x, h x * F x| ≤ ε * (3 * ∫ x, |h x|) + ‖F‖ * (ε + 2 * (∫ x, |h x|) * ε) := by
  have hN0 : 0 < N := by omega
  have hp : (0 : ℝ) < N := by exact_mod_cast hN0
  have hp2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 ≤ ε := le_trans (by positivity) hNε
  set S := Finset.range N ×ˢ Finset.range N with hS
  set q : ℝ := ∫ x in blk 0 (1 / N) ×ˢ blk (1 / N) (1 / N), h x with hq
  set H₁ : ℝ := ∫ x, |h x| with hH1
  have hH0 : 0 ≤ H₁ := integral_nonneg fun x => abs_nonneg _
  have hoff : ∀ p ∈ S, p.1 ≠ p.2 → ∫ x in cell N p, h x = q := by
    intro p hpS hne
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpS
    refine block_const hi.aestronglyMeasurable hc (by positivity) ?_ (by positivity)
      (idx_le hN0 hpS.1) (by positivity) (idx_le hN0 hpS.2) ?_
    · rw [← add_div, div_le_one hp]; linarith
    · rcases lt_or_gt_of_ne hne with h1 | h1
      · left
        rw [← add_div, div_le_div_iff_of_pos_right hp]; exact_mod_cast h1
      · right
        rw [← add_div, div_le_div_iff_of_pos_right hp]; exact_mod_cast h1
  -- the common value is small
  have hm : |N ^ 2 * q| ≤ 2 * H₁ := by
    have e1 : ∑ p ∈ (Finset.range N).offDiag, ∫ x in cell N p, h x = (N * N - N : ℝ) * q := by
      rw [Finset.sum_congr rfl fun p hp' => hoff p (by
        rw [Finset.mem_offDiag] at hp'
        exact Finset.mem_product.2 ⟨hp'.1, hp'.2.1⟩) (Finset.mem_offDiag.1 hp').2.2]
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (Nat.le_mul_self N), Nat.cast_mul]
    have e2 : |∑ p ∈ (Finset.range N).offDiag, ∫ x in cell N p, h x| ≤ H₁ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hH1, ← sum_cells hN0 hi.abs]
      refine (Finset.sum_le_sum fun p _ => abs_integral_le_integral_abs).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
        integral_nonneg fun x => abs_nonneg _
      intro p hp'
      rw [Finset.mem_offDiag] at hp'
      exact Finset.mem_product.2 ⟨hp'.1, hp'.2.1⟩
    rw [e1, abs_mul, abs_of_nonneg (by nlinarith)] at e2
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg q, mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hp2)) (abs_nonneg q)]
  set m : ℝ := N ^ 2 * q with hmdef
  have hgi : Integrable (fun x => h x - m) volume := hi.sub (integrable_const m)
  have hFi : ∀ {f : Sq → ℝ}, Integrable f volume → Integrable (fun x => f x * F x) volume :=
    fun hf => hf.mul_bdd (c := ‖F‖) F.continuous.aestronglyMeasurable
      (ae_of_all _ F.norm_coe_le_norm)
  have hg1 : ∫ x, |h x - m| ≤ 3 * H₁ := by
    have : ∫ x, |h x - m| ≤ ∫ x, (|h x| + |m|) :=
      integral_mono hgi.abs (hi.abs.add (integrable_const _)) fun x => abs_sub _ _
    rw [integral_add hi.abs (integrable_const _)] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  have hgoff : ∀ p ∈ S, p.1 ≠ p.2 → ∫ x in cell N p, (h x - m) = 0 := by
    intro p hpS hne
    rw [integral_sub hi.integrableOn (integrable_const m).integrableOn, hoff p hpS hne]
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpS
    rw [setIntegral_const, cell_volume hN0 hpS.1 hpS.2, smul_eq_mul, hmdef]
    field_simp
    ring
  have hgF : ∫ x, h x * F x = ∫ x, (h x - m) * F x := by
    simp_rw [sub_mul]
    rw [integral_sub (hFi hi) (hFi (integrable_const m)), integral_const_mul, hF]
    ring
  let pt : ℕ → unitInterval := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / N)
  have hpt : ∀ i < N, (pt i : ℝ) = (i : ℝ) / N := by
    intro i hiN
    have h1 : (i : ℝ) / N ≤ 1 := by
      have := idx_le hN0 hiN
      have h2 : (0 : ℝ) ≤ 1 / N := by positivity
      linarith
    simp only [pt, projIcc_of_mem zero_le_one (show (i : ℝ) / N ∈ Icc (0 : ℝ) 1 from
      ⟨by positivity, h1⟩)]
  have hdist : ∀ i < N, ∀ y ∈ blk ((i : ℝ) / N) (1 / N), dist y (pt i) ≤ 1 / N := by
    intro i hiN y hy
    rw [Subtype.dist_eq, hpt i hiN, Real.dist_eq, abs_le]
    have h2 : (0 : ℝ) ≤ 1 / N := by positivity
    have h3 : (i : ℝ) / N ≤ y := hy.1
    have h4 : (y : ℝ) < (i : ℝ) / N + 1 / N := hy.2
    constructor <;> linarith
  -- each cell separately
  have hcell : ∀ p ∈ S, |∫ x in cell N p, (h x - m) * F x| ≤
      ε * (∫ x in cell N p, |h x - m|) +
        (if p.1 = p.2 then ‖F‖ * ∫ x in cell N p, |h x - m| else 0) := by
    intro p hpS
    have hpS' := hpS
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpS
    set v := F (pt p.1, pt p.2) with hv
    have e1 : ∫ x in cell N p, (h x - m) * F x =
        (∫ x in cell N p, (h x - m) * (F x - v)) + (∫ x in cell N p, (h x - m)) * v := by
      rw [← integral_mul_const, ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        ring
      · have : (fun x => (h x - m) * (F x - v)) =
            fun x => (h x - m) * F x - (h x - m) * v := by ext x; ring
        rw [this]
        exact ((hFi hgi).sub (hgi.mul_const v)).integrableOn
      · exact (hgi.mul_const v).integrableOn
    have e2 : |∫ x in cell N p, (h x - m) * (F x - v)| ≤ ε * ∫ x in cell N p, |h x - m| := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hgi.abs.const_mul ε).integrableOn ?_
      refine (ae_restrict_iff' (cell_measurable N p)).2 (ae_of_all _ fun x hx => ?_)
      rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (hosc _ _ ?_) (abs_nonneg _)
      rw [Prod.dist_eq]
      exact max_le (hdist _ hpS.1 _ hx.1) (hdist _ hpS.2 _ hx.2)
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add e2 ?_)
    split_ifs with hpp
    · rw [abs_mul, mul_comm]
      exact mul_le_mul (F.norm_coe_le_norm _) abs_integral_le_integral_abs (abs_nonneg _)
        (norm_nonneg _)
    · rw [hgoff p hpS' hpp]; simp
  have hdiag : ∑ p ∈ S, (if p.1 = p.2 then ‖F‖ * ∫ x in cell N p, |h x - m| else 0) ≤
      ‖F‖ * (ε + 2 * H₁ * ε) := by
    have e1 : ∑ p ∈ S, (if p.1 = p.2 then ‖F‖ * ∫ x in cell N p, |h x - m| else 0) =
        ‖F‖ * ∫ x in diagCells N, |h x - m| := by
      rw [hS, Finset.sum_product, diagCells, integral_biUnion_finset _
        (fun p _ => cell_measurable N _) ?_ (fun p _ => hgi.abs.integrableOn), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i hi' => ?_
        simp only
        rw [Finset.sum_ite_eq, if_pos hi']
      · intro i _ j _ hij
        exact cell_disjoint hN0 univ (mem_univ _) (mem_univ _) fun h' => hij (Prod.ext_iff.1 h').1
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have e2 : ∫ x in diagCells N, |h x - m| ≤ ∫ x in diagCells N, (|h x| + |m|) :=
      integral_mono hgi.abs.integrableOn (hi.abs.add (integrable_const _)).integrableOn
        fun x => abs_sub _ _
    rw [integral_add hi.abs.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      smul_eq_mul] at e2
    have e3 : (volume : Measure Sq).real (diagCells N) ≤ ε :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (diag_volume hN0)).trans hNε
    have e4 : (volume : Measure Sq).real (diagCells N) * |m| ≤ ε * (2 * H₁) :=
      mul_le_mul e3 hm (abs_nonneg _) hε
    linarith
  rw [hgF, ← sum_cells hN0 (hFi hgi)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_cells hN0 hgi.abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hg1 hε) hdiag

lemma invariant_orth (hi : Integrable h volume) (hc : ∀ c, (fun x => h (tau2 c x)) =ᵐ[volume] h)
    (F : C(Sq, ℝ)) (hF : ∫ x, F x = 0) : ∫ x, h x * F x = 0 := by
  set H₁ : ℝ := ∫ x, |h x| with hH1
  have hH0 : 0 ≤ H₁ := integral_nonneg fun x => abs_nonneg _
  set K : ℝ := 3 * H₁ + ‖F‖ * (1 + 2 * H₁) with hK
  have hK0 : 0 ≤ K := by positivity
  have main : ∀ ε > 0, |∫ x, h x * F x| ≤ ε * K := by
    intro ε hε
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous F.continuous) ε hε
    have t0 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have t1 : Tendsto (fun N : ℕ => (volume : Measure Sq) (diagCells N)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun N : ℕ => ENNReal.ofReal (1 / (N : ℝ)))
        (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal t0)
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact diag_volume hN
    have t2 := hi.abs.tendsto_setIntegral_nhds_zero t1
    obtain ⟨N, h1, h2, h3, h4⟩ := ((eventually_ge_atTop 2).and
      ((t0.eventually (gt_mem_nhds hδ)).and ((t0.eventually (gt_mem_nhds hε)).and
        (t2.eventually (gt_mem_nhds hε))))).exists
    refine (invariant_bound hi hc F hF h1 (fun x y hxy => ?_) h4.le h3.le).trans (le_of_eq ?_)
    · have := hosc (lt_of_le_of_lt hxy h2)
      rw [Real.dist_eq] at this
      exact this.le
    · rw [hK]; ring
  by_contra hne
  have hpos : 0 < |∫ x, h x * F x| := abs_pos.2 hne
  have := main (|∫ x, h x * F x| / (2 * (K + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

lemma openPos : (volume : Measure unitInterval).IsOpenPosMeasure := by
  refine ⟨fun O hO hne => ?_⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨x, hx⟩ := hne
  have h1 : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact x.2
  have h2 : (V ∩ Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.1 h1 V hV hx
  have h3 : 0 < volume (V ∩ Ioo (0 : ℝ) 1) := (hV.inter isOpen_Ioo).measure_pos volume h2
  rw [← Measure.map_apply measurable_subtype_coe hV.measurableSet, map_val,
    Measure.restrict_apply hV.measurableSet]
  exact (h3.trans_le (measure_mono (inter_subset_inter_right V Ioo_subset_Icc_self))).ne'

lemma fixed_orth (k : Lp ℝ 2 (volume : Measure Sq))
    (hk : ∀ᵐ c : Sq, U c k = k) (F : C(Sq, ℝ)) (hF : ∫ x, F x = 0) :
    ⟪k, emb volume F⟫_ℝ = 0 := by
  have := openPos
  have hall : (fun c => U c k) = fun _ => k :=
    ((U_continuous k).ae_eq_iff_eq volume continuous_const).1 hk
  have hc : ∀ c, (fun x => k (tau2 c x)) =ᵐ[volume] k := by
    intro c
    have h1 := U_coe c k
    rw [congrFun hall c] at h1
    exact h1.symm
  have hi : Integrable k volume := (Lp.memLp k).integrable (by norm_num)
  rw [inner_eq]
  refine Eq.trans (integral_congr_ae ?_) (invariant_orth hi hc F hF)
  filter_upwards [emb_coe volume F] with x hx
  rw [hx]

end Invariant

/-! ### Cesàro means -/

section Cesaro

lemma cesaro_abs_of_sq (e : ℕ → ℝ)
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, e n ^ 2) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |e n|) / N) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
  refine Real.le_sqrt_of_sq_le ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => |e n|)
  simp only [Finset.card_range, sq_abs] at this
  rw [div_pow, div_le_div_iff₀ (by positivity) hp]
  nlinarith

lemma cesaro_dense {H : Type*} [NormedAddCommGroup H] (E : ℕ → H → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hE : ∀ n x y, |E n x - E n y| ≤ L * ‖x - y‖) {ι : Type*} (d : ι → H) (hd : DenseRange d)
    (h : ∀ i, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |E n (d i)|) / N) atTop (𝓝 0))
    (x : H) : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |E n x|) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x (show 0 < ε / (2 * (L + 1)) by positivity)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (h i)) (ε / 2) (by positivity)
  have hLe : L * ‖x - d i‖ ≤ ε / 2 := by
    rw [dist_eq_norm] at hi
    have h1 : L * ‖x - d i‖ ≤ (L + 1) * (ε / (2 * (L + 1))) :=
      mul_le_mul (by linarith) hi.le (norm_nonneg _) (by linarith)
    refine h1.trans (le_of_eq ?_)
    field_simp
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h2 := hN₀ N (le_of_max_le_left hN)
  have hp : (0 : ℝ) < N := by exact_mod_cast (le_of_max_le_right hN)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h2 ⊢
  have h3 : ∑ n ∈ Finset.range N, |E n x| ≤ ∑ n ∈ Finset.range N, |E n (d i)| + N * (ε / 2) := by
    have : ∑ n ∈ Finset.range N, |E n x| ≤ ∑ n ∈ Finset.range N, (|E n (d i)| + ε / 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have h4 := (hE n x (d i)).trans hLe
      have h5 := abs_sub_abs_le_abs_sub (E n x) (E n (d i))
      linarith
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h6 : (∑ n ∈ Finset.range N, |E n x|) / N ≤
      (∑ n ∈ Finset.range N, |E n (d i)|) / N + ε / 2 := by
    rw [div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
    linarith
  linarith

lemma cesaro_shift (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (K : ℝ) (hK : ∀ n, a n ≤ K)
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, a n) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, a n) / N) atTop (𝓝 0) := by
  have h1 := h.add (tendsto_const_div_atTop_nhds_zero_nat K)
  rw [add_zero] at h1
  refine squeeze_zero (fun N => div_nonneg (Finset.sum_nonneg fun n _ => h0 n) (by positivity))
    (fun N => ?_) h1
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ n ∈ Finset.Icc 1 N, a n ≤ ∑ n ∈ Finset.range (N + 1), a n :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
          rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega) fun n _ _ => h0 n
    _ ≤ ∑ n ∈ Finset.range N, a n + K := by
        rw [Finset.sum_range_succ]; linarith [hK N]

end Cesaro

/-! ### The composed shuffles -/

section Walk

/-- The composition of the first `n` cuts, on the unit interval. -/
noncomputable def SI (p : ℕ → Sq) : ℕ → unitInterval → unitInterval
  | 0 => id
  | n + 1 => tau (p n) ∘ SI p n

lemma SI_preserving (p : ℕ → Sq) (n : ℕ) : MeasurePreserving (SI p n) volume volume := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (tau_preserving (p n)).comp ih

lemma walk_inner (p : ℕ → Sq) (G F : Lp ℝ 2 (volume : Measure Sq)) (n : ℕ) :
    ⟪F, walk (fun c => U (rev c)) G p n⟫_ℝ = ∫ x, F (Prod.map (SI p n) (SI p n) x) * G x := by
  induction n generalizing F with
  | zero => rw [walk, inner_eq]; rfl
  | succ n ih =>
    rw [walk, ← U_adjoint, ih]
    refine integral_congr_ae ?_
    have hq := ((SI_preserving p n).prod (SI_preserving p n)).quasiMeasurePreserving
    filter_upwards [hq.ae (U_coe (p n) F)] with x hx
    rw [hx]
    rfl

/-- The correlation defect of two square integrable functions after `n` cuts. -/
noncomputable def E (p : ℕ → Sq) (n : ℕ) (f g : Lp ℝ 2 (volume : Measure unitInterval)) : ℝ :=
  (∫ x, f (SI p n x) * g x) - (∫ x, f x) * ∫ x, g x

lemma E_eq (p : ℕ → Sq) (n : ℕ) (f g : Lp ℝ 2 (volume : Measure unitInterval)) :
    E p n f g = ⟪Lp.compMeasurePreservingₗᵢ ℝ (SI p n) (SI_preserving p n) f, g⟫_ℝ -
      (∫ x, f x) * ∫ x, g x := by
  rw [inner_eq, E]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (SI_preserving p n)] with x hx
  change _ = (Lp.compMeasurePreserving (SI p n) (SI_preserving p n) f) x * _
  rw [hx]; rfl

lemma int_Lp (f : Lp ℝ 2 (volume : Measure unitInterval)) : Integrable f volume :=
  (Lp.memLp f).integrable (by norm_num)

lemma abs_int_le (f : Lp ℝ 2 (volume : Measure unitInterval)) : |∫ x, f x| ≤ ‖f‖ := by
  have h1 : ∫ x, f x = ⟪f, emb volume (1 : C(unitInterval, ℝ))⟫_ℝ := by
    rw [inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [emb_coe volume (1 : C(unitInterval, ℝ))] with x hx
    rw [hx]; simp
  have h2 : ‖emb (volume : Measure unitInterval) (1 : C(unitInterval, ℝ))‖ = 1 := by
    have : ‖emb (volume : Measure unitInterval) (1 : C(unitInterval, ℝ))‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      have : ∫ x, (emb (volume : Measure unitInterval) (1 : C(unitInterval, ℝ))) x ^ 2 =
          ∫ _ : unitInterval, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [emb_coe volume (1 : C(unitInterval, ℝ))] with x hx
        rw [hx]; simp
      rw [this]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h2, mul_one]

lemma E_bound (p : ℕ → Sq) (n : ℕ) (f g : Lp ℝ 2 (volume : Measure unitInterval)) :
    |E p n f g| ≤ 2 * ‖f‖ * ‖g‖ := by
  rw [E_eq]
  refine (abs_sub _ _).trans ?_
  have h1 := abs_real_inner_le_norm
    (Lp.compMeasurePreservingₗᵢ ℝ (SI p n) (SI_preserving p n) f) g
  rw [LinearIsometry.norm_map] at h1
  have h2 := mul_le_mul (abs_int_le f) (abs_int_le g) (abs_nonneg _) (norm_nonneg _)
  rw [abs_mul]
  linarith

lemma int_sub (f g : Lp ℝ 2 (volume : Measure unitInterval)) :
    ∫ x, (f - g) x = (∫ x, f x) - ∫ x, g x := by
  rw [← integral_sub (int_Lp f) (int_Lp g)]
  exact integral_congr_ae (Lp.coeFn_sub f g)

lemma E_sub_left (p : ℕ → Sq) (n : ℕ) (f f' g : Lp ℝ 2 (volume : Measure unitInterval)) :
    E p n f g - E p n f' g = E p n (f - f') g := by
  simp only [E_eq, map_sub, inner_sub_left, int_sub]; ring

lemma E_sub_right (p : ℕ → Sq) (n : ℕ) (f g g' : Lp ℝ 2 (volume : Measure unitInterval)) :
    E p n f g - E p n f g' = E p n f (g - g') := by
  simp only [E_eq, inner_sub_right, int_sub]; ring

/-- Passing from a dense family to all square integrable functions, for one sequence of cuts. -/
lemma E_all (p : ℕ → Sq) {ι : Type*} (d : ι → Lp ℝ 2 (volume : Measure unitInterval))
    (hd : DenseRange d)
    (h : ∀ i j, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |E p n (d i) (d j)|) / N)
      atTop (𝓝 0)) (f g : Lp ℝ 2 (volume : Measure unitInterval)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |E p n f g|) / N) atTop (𝓝 0) := by
  refine cesaro_dense (fun n x => E p n x g) (2 * ‖g‖) (by positivity) (fun n x y => ?_) d hd
    (fun i => ?_) f
  · rw [E_sub_left]
    refine (E_bound _ _ _ _).trans (le_of_eq (by ring))
  · refine cesaro_dense (fun n x => E p n (d i) x) (2 * ‖d i‖) (by positivity) (fun n x y => ?_)
      d hd (fun j => h i j) g
    rw [E_sub_right]
    exact E_bound _ _ _ _

/-- The square of a correlation defect is a correlation of two cards. -/
lemma E_sq (p : ℕ → Sq) (n : ℕ) (f g : C(unitInterval, ℝ)) (F G : C(Sq, ℝ))
    (hF : ∀ x, F x = (f x.1 - ∫ y, f y) * (f x.2 - ∫ y, f y)) (hG : ∀ x, G x = g x.1 * g x.2) :
    ⟪emb volume F, walk (fun c => U (rev c)) (emb volume G) p n⟫_ℝ =
      E p n (emb volume f) (emb volume g) ^ 2 := by
  have hS := SI_preserving p n
  have hq := (hS.prod hS).quasiMeasurePreserving
  have hci : ∀ k : C(unitInterval, ℝ), Integrable k volume := fun k =>
    Integrable.of_bound k.continuous.aestronglyMeasurable ‖k‖ (ae_of_all _ k.norm_coe_le_norm)
  have e1 : E p n (emb volume f) (emb volume g) =
      ∫ x, (f (SI p n x) - ∫ y, f y) * g x := by
    have a1 : ∫ x, (emb volume f) (SI p n x) * (emb volume g) x = ∫ x, f (SI p n x) * g x := by
      refine integral_congr_ae ?_
      filter_upwards [hS.quasiMeasurePreserving.ae (emb_coe volume f), emb_coe volume g]
        with x h1 h2
      rw [h1, h2]
    have a2 : Integrable (fun x => f (SI p n x) * g x) volume :=
      (hci g).bdd_mul (c := ‖f‖) (f.continuous.measurable.comp hS.measurable).aestronglyMeasurable
        (ae_of_all _ fun x => f.norm_coe_le_norm _)
    rw [E, a1, integral_congr_ae (emb_coe volume f), integral_congr_ae (emb_coe volume g)]
    simp_rw [sub_mul]
    rw [integral_sub a2 ((hci g).const_mul _), integral_const_mul]
  rw [walk_inner, e1, sq, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [hq.ae (emb_coe volume F), emb_coe volume G] with x h1 h2
  rw [h1, h2, hF, hG]
  simp only [Prod.map_fst, Prod.map_snd]
  ring

lemma F_mean (f : C(unitInterval, ℝ)) (F : C(Sq, ℝ))
    (hF : ∀ x, F x = (f x.1 - ∫ y, f y) * (f x.2 - ∫ y, f y)) : ∫ x, F x = 0 := by
  have hci : Integrable f volume :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have h0 : ∫ x, (f x - ∫ y, f y) = 0 := by
    rw [integral_sub hci (integrable_const _)]; simp
  simp_rw [hF]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => f x - ∫ y, f y)
    (fun x => f x - ∫ y, f y), h0, zero_mul]

end Walk

/-! ### The random cuts -/

section Final
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem all_functions (X : ℕ → Ω → Sq) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, P.map (X n) = volume) (c₀ : Sq)
    (hind : ∀ n, IndepFun (fun ω i => if i < n then X i ω else c₀ : Ω → ℕ → Sq) (X n) P) :
    ∀ᵐ ω ∂P, ∀ f g : Lp ℝ 2 (volume : Measure unitInterval),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, |E (fun i => X i ω) n f g|) / N)
        atTop (𝓝 0) := by
  set d : ℕ → Lp ℝ 2 (volume : Measure unitInterval) := fun i =>
    emb volume (TopologicalSpace.denseSeq C(unitInterval, ℝ) i) with hd
  have hdd : DenseRange d :=
    (ContinuousMap.toLp_denseRange (p := 2) (E := ℝ) (𝕜 := ℝ)
      (μ := (volume : Measure unitInterval)) (by norm_num)).comp
      (TopologicalSpace.denseRange_denseSeq _)
      (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure unitInterval) ℝ).continuous
  have key : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, |E (fun i => X i ω) n (d i) (d j)|) / N) atTop (𝓝 0) := by
    intro i j
    set f := TopologicalSpace.denseSeq C(unitInterval, ℝ) i
    set g := TopologicalSpace.denseSeq C(unitInterval, ℝ) j
    let F : C(Sq, ℝ) := ⟨fun x => (f x.1 - ∫ y, f y) * (f x.2 - ∫ y, f y), by fun_prop⟩
    let G : C(Sq, ℝ) := ⟨fun x => g x.1 * g x.2, by fun_prop⟩
    filter_upwards [cesaro_inner (volume : Measure Sq) U U_continuous rev rev_cont U_adjoint X hX
      hlaw c₀ hind (emb volume F) (emb volume G)
      (fun k hk => fixed_orth k hk F (F_mean f F fun _ => rfl))] with ω hω
    refine cesaro_abs_of_sq _ (hω.congr fun N => ?_)
    congr 1
    exact Finset.sum_congr rfl fun n _ => E_sq _ n f g F G (fun _ => rfl) fun _ => rfl
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω hω
  exact E_all _ d hdd hω

/-- The two ends of the `n`-th cut as a point of the unit square. -/
noncomputable def ends (Y Z : ℕ+ → Ω → ℝ) (n : ℕ) (ω : Ω) : Sq :=
  (projIcc 0 1 zero_le_one (Y n.succPNat ω), projIcc 0 1 zero_le_one (Z n.succPNat ω))

lemma proj_meas : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable

lemma proj_law {f : Ω → ℝ} (hf : Measurable f) (h : P.map f = volume.restrict (Icc 0 1)) :
    P.map (fun ω => projIcc (0 : ℝ) 1 zero_le_one (f ω)) = (volume : Measure unitInterval) := by
  have h1 : (projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val : unitInterval → unitInterval) = id := by
    ext x; simp
  have h2 := Measure.map_map (μ := (volume : Measure unitInterval)) proj_meas
    measurable_subtype_coe
  rw [h1, Measure.map_id, map_val, ← h, Measure.map_map proj_meas hf] at h2
  exact h2

lemma ends_meas {Y Z : ℕ+ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (n : ℕ) : Measurable (ends Y Z n) :=
  (proj_meas.comp (hY _)).prodMk (proj_meas.comp (hZ _))

lemma ends_law {Y Z : ℕ+ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun (Sum.elim Y Z) P) (lY : ∀ i, P.map (Y i) = volume.restrict (Icc 0 1))
    (lZ : ∀ i, P.map (Z i) = volume.restrict (Icc 0 1)) (n : ℕ) :
    P.map (ends Y Z n) = volume := by
  have h1 : IndepFun (Y n.succPNat) (Z n.succPNat) P :=
    hi.indepFun (i := Sum.inl n.succPNat) (j := Sum.inr n.succPNat) (by simp)
  have h2 := h1.comp proj_meas proj_meas
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (proj_meas.comp (hY _)).aemeasurable
    (proj_meas.comp (hZ _)).aemeasurable).1 h2
  have h4 := proj_law (hY n.succPNat) (lY _)
  have h5 := proj_law (hZ n.succPNat) (lZ _)
  rw [Function.comp_def, Function.comp_def, h4, h5] at h3
  exact h3

lemma ends_indep {Y Z : ℕ+ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun (Sum.elim Y Z) P) (c₀ : Sq) (n : ℕ) :
    IndepFun (fun ω i => if i < n then ends Y Z i ω else c₀ : Ω → ℕ → Sq) (ends Y Z n) P := by
  classical
  set A : Finset (ℕ+ ⊕ ℕ+) := ((Finset.range n).image Nat.succPNat).disjSum
    ((Finset.range n).image Nat.succPNat) with hA
  set B : Finset (ℕ+ ⊕ ℕ+) := ({n.succPNat} : Finset ℕ+).disjSum {n.succPNat} with hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro (x | x) h1 h2
    · simp only [hA, hB, Finset.inl_mem_disjSum, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton] at h1 h2
      obtain ⟨i, h3, rfl⟩ := h1
      exact h3.ne (Nat.succPNat_injective h2)
    · simp only [hA, hB, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton] at h1 h2
      obtain ⟨i, h3, rfl⟩ := h1
      exact h3.ne (Nat.succPNat_injective h2)
  have hm : ∀ i, Measurable (Sum.elim Y Z i) := by
    rintro (i | i)
    · exact hY i
    · exact hZ i
  have h0 := hi.indepFun_finset A B hAB hm
  have mA : ∀ i, i < n → Sum.inl i.succPNat ∈ A ∧ Sum.inr i.succPNat ∈ A := by
    intro i h
    simp only [hA, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_image,
      Finset.mem_range]
    exact ⟨⟨i, h, rfl⟩, ⟨i, h, rfl⟩⟩
  have mB : Sum.inl n.succPNat ∈ B ∧ Sum.inr n.succPNat ∈ B := by simp [hB]
  let φ : (A → ℝ) → ℕ → Sq := fun v i => if h : i < n then
    (projIcc 0 1 zero_le_one (v ⟨_, (mA i h).1⟩), projIcc 0 1 zero_le_one (v ⟨_, (mA i h).2⟩))
    else c₀
  let ψ : (B → ℝ) → Sq := fun v =>
    (projIcc 0 1 zero_le_one (v ⟨_, mB.1⟩), projIcc 0 1 zero_le_one (v ⟨_, mB.2⟩))
  have hφ : Measurable φ := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i < n
    · simp only [φ, h, dif_pos]
      exact (proj_meas.comp (measurable_pi_apply _)).prodMk
        (proj_meas.comp (measurable_pi_apply _))
    · simp only [φ, h, dif_neg, not_false_eq_true]
      exact measurable_const
  have hψ : Measurable ψ := (proj_meas.comp (measurable_pi_apply _)).prodMk
    (proj_meas.comp (measurable_pi_apply _))
  have h1 := h0.comp hφ hψ
  have e : (fun ω i => if i < n then ends Y Z i ω else c₀ : Ω → ℕ → Sq) =
      φ ∘ fun a (i : A) => Sum.elim Y Z i a := by
    funext ω i
    simp only [φ, Function.comp_apply]
    split_ifs <;> rfl
  rw [e]
  exact h1

lemma ae_mem {f : Ω → ℝ} (hf : Measurable f) (h : P.map f = volume.restrict (Icc 0 1)) :
    ∀ᵐ ω ∂P, f ω ∈ Icc (0 : ℝ) 1 := by
  refine ae_of_ae_map hf.aemeasurable ?_
  rw [h]
  exact ae_restrict_mem measurableSet_Icc

lemma composed_eq {Y Z : ℕ+ → Ω → ℝ} {ω : Ω} (h : ∀ i, Y i ω ∈ Icc (0 : ℝ) 1 ∧
    Z i ω ∈ Icc (0 : ℝ) 1) (n : ℕ) (x : unitInterval) :
    composed Y Z n ω x = SI (fun i => ends Y Z i ω) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [composed, Function.comp_apply, ih, SI, Function.comp_apply, cut, tau]
    simp only [lo, hi, ends, projIcc_of_mem zero_le_one (h n.succPNat).1,
      projIcc_of_mem zero_le_one (h n.succPNat).2]

theorem main_proof (Y Z : ℕ+ → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun (Sum.elim Y Z) P) (lY : ∀ i, P.map (Y i) = volume.restrict (Icc 0 1))
    (lZ : ∀ i, P.map (Z i) = volume.restrict (Icc 0 1)) :
    (∀ᵐ ω ∂P, ∀ n : ℕ+, MapsTo (cut Y Z n ω) (Icc 0 1) (Icc 0 1) ∧
      MeasurePreserving (cut Y Z n ω) (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1))) ∧
    ∀ᵐ ω ∂P, ∀ A B : Set ℝ, A ⊆ Icc 0 1 → B ⊆ Icc 0 1 → MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        |volume.real (composed Y Z n ω ⁻¹' B ∩ A) - volume.real A * volume.real B|) / (N : ℝ))
        atTop (𝓝 0) := by
  have hgood : ∀ᵐ ω ∂P, ∀ i, Y i ω ∈ Icc (0 : ℝ) 1 ∧ Z i ω ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun i => (ae_mem (hY i) (lY i)).and (ae_mem (hZ i) (lZ i))
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood] with ω h n
    exact ⟨fun x hx => shuffle_mapsTo (le_min (h n).1.1 (h n).2.1) min_le_max
      (max_le (h n).1.2 (h n).2.2) hx, shuffle_preserving (le_min (h n).1.1 (h n).2.1) min_le_max
      (max_le (h n).1.2 (h n).2.2)⟩
  · filter_upwards [hgood, all_functions (ends Y Z) (ends_meas hY hZ) (ends_law hY hZ hi lY lZ)
      ((0, 0) : Sq) (ends_indep hY hZ hi _)] with ω h hω A B hA hB mA mB
    set p : ℕ → Sq := fun i => ends Y Z i ω with hp
    have mA' : MeasurableSet (Subtype.val ⁻¹' A : Set unitInterval) := measurable_subtype_coe mA
    have mB' : MeasurableSet (Subtype.val ⁻¹' B : Set unitInterval) := measurable_subtype_coe mB
    have vol : ∀ S : Set ℝ, MeasurableSet S → (volume : Measure unitInterval).real
        (Subtype.val ⁻¹' S) = volume.real (S ∩ Icc 0 1) := by
      intro S hS
      rw [Measure.real, ← Measure.map_apply measurable_subtype_coe hS, map_val,
        Measure.restrict_apply hS, Measure.real]
    let f : Lp ℝ 2 (volume : Measure unitInterval) :=
      indicatorConstLp 2 mB' (measure_ne_top _ _) 1
    let g : Lp ℝ 2 (volume : Measure unitInterval) :=
      indicatorConstLp 2 mA' (measure_ne_top _ _) 1
    have hf : ⇑f =ᵐ[volume] (Subtype.val ⁻¹' B).indicator fun _ => 1 := indicatorConstLp_coeFn
    have hg : ⇑g =ᵐ[volume] (Subtype.val ⁻¹' A).indicator fun _ => 1 := indicatorConstLp_coeFn
    have hS := SI_preserving p
    have hE : ∀ n, E p n f g =
        volume.real (composed Y Z n ω ⁻¹' B ∩ A) - volume.real A * volume.real B := by
      intro n
      have m1 : MeasurableSet (SI p n ⁻¹' (Subtype.val ⁻¹' B) ∩ Subtype.val ⁻¹' A) :=
        ((hS n).measurable mB').inter mA'
      have e1 : ∫ x, f (SI p n x) * g x = (volume : Measure unitInterval).real
          (SI p n ⁻¹' (Subtype.val ⁻¹' B) ∩ Subtype.val ⁻¹' A) := by
        rw [← integral_indicator_one m1]
        refine integral_congr_ae ?_
        filter_upwards [(hS n).quasiMeasurePreserving.ae hf, hg] with x h1 h2
        rw [h1, h2]
        by_cases q1 : (SI p n x : ℝ) ∈ B <;> by_cases q2 : (x : ℝ) ∈ A <;>
          simp [Set.indicator, q1, q2]
      have e2 : SI p n ⁻¹' (Subtype.val ⁻¹' B) ∩ Subtype.val ⁻¹' A =
          (Subtype.val ⁻¹' (composed Y Z n ω ⁻¹' B ∩ A) : Set unitInterval) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, composed_eq h n x, hp]
      have m2 : MeasurableSet (composed Y Z n ω ⁻¹' B ∩ A) := by
        refine MeasurableSet.inter ?_ mA
        have : Measurable (composed Y Z n ω) := by
          clear * -
          induction n with
          | zero => exact measurable_id
          | succ n ih => exact (shuffle_measurable _ _).comp ih
        exact this mB
      have e3 : ∫ x, f x = volume.real B := by
        rw [integral_congr_ae hf, ← Pi.one_def, integral_indicator_one mB', vol B mB,
          inter_eq_left.2 hB]
      have e4 : ∫ x, g x = volume.real A := by
        rw [integral_congr_ae hg, ← Pi.one_def, integral_indicator_one mA', vol A mA,
          inter_eq_left.2 hA]
      rw [E, e1, e2, vol _ m2, e3, e4, inter_eq_left.2 (inter_subset_right.trans hA), mul_comm]
    have := cesaro_shift _ (fun n => abs_nonneg _) (2 * ‖f‖ * ‖g‖) (fun n => E_bound p n f g)
      (hω f g)
    simpa only [hE] using this

end Final

end OMA.S_mo_433945_c2.Pf

theorem OMA.solution : type_of% @OMA.S_mo_433945_c2.main := by
  intro Ω _ P _ Y Z hY hZ hi lY lZ
  exact OMA.S_mo_433945_c2.Pf.main_proof Y Z hY hZ hi lY lZ
