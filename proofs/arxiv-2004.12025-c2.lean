import OMAStatements.S_arxiv_2004_12025_c2
import Mathlib

/-!
Proof of arxiv-2004.12025-c2. Source of the statement: M. Duerinckx and C. Shirley, A new spectral
analysis of stationary random Schrödinger operators, https://arxiv.org/abs/2004.12025, Proposition
on the instability of the bound state.

Idea. Differentiating the weak eigenvalue equation at lam = 0 gives u in L²(Ω) with
⟨H φ, u⟩ + ⟨φ, V⟩ = e ⟨φ, 1⟩ for all test functions φ, where H = H_{k,0}. Take φ = ∫ g(x) T_x V dx, g in the
Schwartz class (first with V replaced by simple functions, to have bounded test functions). With
ĝ(y) = ∫ g(x) exp(i x·y) dx and p(y) = |y|² + 2 k·y = |y + k|² - |k|², this gives
|∫ ĝ dChat|² ≤ K ∫ |p ĝ|² dChat. For ĝ a smooth bump equal to 1 on the shell of half-width ε around the
sphere |y + k| = |k| and supported in the shell of half-width 7 ε, the masses m(ε) of the shells satisfy
(m(ε)/ε)² ≤ K' m(7 ε), which tends to 0, whereas m(ε)/ε has a positive limit.
-/

namespace OMA.P_arxiv_2004_12025_c2

open MeasureTheory Filter Topology InnerProductSpace OMA.S_arxiv_2004_12025_c2

section PhiSec

open scoped SchwartzMap LineDeriv

variable {d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]

/-- The average `∫ g (x - y) • a x dx`. -/
noncomputable def Phi (a : Space d → B) (g : 𝓢(Space d, ℂ)) (y : Space d) : B :=
  ∫ x, g (x - y) • a x

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
theorem phi_integrable {a : Space d → B} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (g : 𝓢(Space d, ℂ)) (y : Space d) :
    Integrable (fun x => g (x - y) • a x) := by
  have h1 : Integrable (fun x => g (x - y)) := (g.integrable (μ := volume)).comp_sub_right y
  refine Integrable.mono' (h1.norm.mul_const M) (h1.aestronglyMeasurable.smul ha) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem schwartz_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : 𝓢(Space d, F)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
  refine ⟨2 ^ (d + 1) * ((Finset.Iic ((d + 1, 0) : ℕ × ℕ)).sup
    fun m => SchwartzMap.seminorm ℝ m.1 m.2) h, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 1, 0)) (k := d + 1)
    (n := 0) le_rfl le_rfl h x
  rw [norm_iteratedFDeriv_zero] at this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact this

theorem phi_hasFDerivAt {a : Space d → B} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (g : 𝓢(Space d, ℂ)) (y : Space d) :
    HasFDerivAt (Phi a g)
      (∫ x, -((fderiv ℝ g (x - y)).smulRight (a x) : Space d →L[ℝ] B)) y ∧
    Integrable (fun x => -((fderiv ℝ g (x - y)).smulRight (a x) : Space d →L[ℝ] B)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  obtain ⟨C, hC, hCb⟩ := schwartz_decay (SchwartzMap.fderivCLM ℝ (Space d) ℂ g)
  have hCb' : ∀ x, ‖fderiv ℝ g x‖ ≤ C * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
    intro x; simpa using hCb x
  set bound : Space d → ℝ := fun x => C * 2 ^ (d + 1) * M * ((1 + ‖x - y‖) ^ (d + 1))⁻¹ with hbound
  have hbi : Integrable bound := by
    have h1 : Integrable (fun x : Space d => (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
      integrable_one_add_norm (by simp)
    have h2 := (h1.comp_sub_right y).const_mul (C * 2 ^ (d + 1) * M)
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hbound]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hmeas : AEStronglyMeasurable
      (fun x => -((fderiv ℝ g (x - y)).smulRight (a x) : Space d →L[ℝ] B)) volume := by
    have h1 : Continuous fun x : Space d => fderiv ℝ g (x - y) :=
      ((g.smooth 1).continuous_fderiv (by simp)).comp (continuous_id.sub continuous_const)
    have h2 : Continuous fun p : (Space d →L[ℝ] ℂ) × B =>
        ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] B →L[ℝ] B).flip p.2).comp p.1 :=
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] B →L[ℝ] B).flip.continuous.comp
        continuous_snd).clm_comp continuous_fst
    have h3 := (h2.comp_aestronglyMeasurable (h1.aestronglyMeasurable.prodMk ha)).neg
    refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
    ext v
    simp
  have hle : ∀ x, ∀ z ∈ Metric.ball y 1,
      ‖-((fderiv ℝ g (x - z)).smulRight (a x) : Space d →L[ℝ] B)‖ ≤ bound x := by
    intro x z hz
    rw [norm_neg]
    have h0 : ‖((fderiv ℝ g (x - z)).smulRight (a x) : Space d →L[ℝ] B)‖
        ≤ ‖fderiv ℝ g (x - z)‖ * ‖a x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖fderiv ℝ g (x - z) v‖ * ‖a x‖ ≤ (‖fderiv ℝ g (x - z)‖ * ‖v‖) * ‖a x‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = _ := by ring
    refine h0.trans ?_
    have h1 : 1 + ‖x - y‖ ≤ 2 * (1 + ‖x - z‖) := by
      have h3 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa using norm_add_le (x - z) (z - y)
      have h4 : ‖z - y‖ < 1 := by simpa [dist_eq_norm] using hz
      have := norm_nonneg (x - z)
      linarith
    have h2 : ((1 + ‖x - z‖) ^ (d + 1))⁻¹ ≤ 2 ^ (d + 1) * ((1 + ‖x - y‖) ^ (d + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 _
    calc ‖fderiv ℝ g (x - z)‖ * ‖a x‖
        ≤ (C * (2 ^ (d + 1) * ((1 + ‖x - y‖) ^ (d + 1))⁻¹)) * M := by
          apply mul_le_mul ((hCb' _).trans (mul_le_mul_of_nonneg_left h2 hC)) (hb x)
            (norm_nonneg _) (by positivity)
      _ = bound x := by simp only [hbound]; ring
  refine ⟨?_, Integrable.mono' hbi hmeas
    (Filter.Eventually.of_forall fun x => hle x y (Metric.mem_ball_self one_pos))⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun z x => g (x - z) • a x)
    (F' := fun z x => -((fderiv ℝ g (x - z)).smulRight (a x) : Space d →L[ℝ] B))
    (bound := bound) (Metric.ball_mem_nhds y one_pos)
    (Filter.Eventually.of_forall fun z => (phi_integrable ha hb g z).aestronglyMeasurable)
    (phi_integrable ha hb g y) hmeas (Filter.Eventually.of_forall fun x => hle x) hbi
    (Filter.Eventually.of_forall fun x z _ => ?_)
  have h1 : HasFDerivAt (fun z : Space d => g (x - z))
      ((fderiv ℝ g (x - z)).comp (-(ContinuousLinearMap.id ℝ (Space d)))) z := by
    have h2 : HasFDerivAt (fun z : Space d => x - z) (-(ContinuousLinearMap.id ℝ (Space d))) z := by
      simpa using (hasFDerivAt_id z).const_sub x
    exact (g.differentiableAt (x := x - z)).hasFDerivAt.comp z h2
  have h3 := h1.smul_const (a x)
  convert h3 using 1
  ext v
  simp

theorem phi_fderiv {a : Space d → B} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (g : 𝓢(Space d, ℂ)) (y v : Space d) :
    fderiv ℝ (Phi a g) y v = - Phi a (∂_{v} g) y := by
  obtain ⟨h1, h2⟩ := phi_hasFDerivAt ha hb g y
  rw [h1.fderiv, ContinuousLinearMap.integral_apply h2, Phi, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem phi_contDiff {a : Space d → B} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (n : ℕ) : ∀ g : 𝓢(Space d, ℂ), ContDiff ℝ n (Phi a g) := by
  induction n with
  | zero =>
    intro g
    have : Differentiable ℝ (Phi a g) := fun y => (phi_hasFDerivAt ha hb g y).1.differentiableAt
    exact_mod_cast contDiff_zero.2 this.continuous
  | succ n ih =>
    intro g
    have h : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Phi a g) := by
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨fun y => (phi_hasFDerivAt ha hb g y).1.differentiableAt, fun h => ?_, fun v => ?_⟩
      · exact absurd h (by simp)
      · simp_rw [phi_fderiv ha hb g _ v]
        exact (ih _).neg
    exact_mod_cast h

/-- The Schwartz function `-Δ g + 2 i ∂_k g`. -/
noncomputable def Lop (k : Space d) (g : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  -(∑ i, ∂_{EuclideanSpace.basisFun (Fin d) ℝ i} (∂_{EuclideanSpace.basisFun (Fin d) ℝ i} g))
    + (2 * Complex.I) • ∂_{k} g

theorem phi_Lop {a : Space d → B} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (k : Space d) (g : 𝓢(Space d, ℂ)) :
    -(Laplacian.laplacian (Phi a g) 0) - (2 * Complex.I) • fderiv ℝ (Phi a g) 0 k
      = Phi a (Lop k g) 0 := by
  have hsec : ∀ v : Space d, fderiv ℝ (fderiv ℝ (Phi a g)) 0 v v = Phi a (∂_{v} (∂_{v} g)) 0 := by
    intro v
    have hd : DifferentiableAt ℝ (fderiv ℝ (Phi a g)) 0 := by
      have := (phi_contDiff ha hb 2 g).fderiv_right (m := 1) (by norm_num)
      exact this.differentiable (by simp) 0
    have h1 : fderiv ℝ (fun y => fderiv ℝ (Phi a g) y v) 0 v
        = fderiv ℝ (fderiv ℝ (Phi a g)) 0 v v := by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    rw [← h1]
    simp_rw [phi_fderiv ha hb g _ v]
    rw [fderiv_fun_neg, _root_.neg_apply, phi_fderiv ha hb, neg_neg]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hsec]
  rw [phi_fderiv ha hb]
  have hi := fun h : 𝓢(Space d, ℂ) => phi_integrable ha hb h 0
  simp only [Phi, Lop] at hi ⊢
  rw [smul_neg, sub_neg_eq_add, ← integral_finsetSum _ (fun i _ => hi _), ← integral_neg,
    ← integral_smul, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply,
      _root_.sum_apply, add_smul, neg_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
  · exact (integrable_finsetSum _ fun i _ => hi _).neg
  · exact (hi _).smul (2 * Complex.I)

end PhiSec
section Meas

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
  [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [VAddInvariantMeasure (Space d) Ω P]

omit [AddAction (Space d) Ω] [MeasurableVAdd₂ (Space d) Ω] [VAddInvariantMeasure (Space d) Ω P] in
/-- Sections of a measurable set of the product depend measurably on the parameter, in `L²`. -/
theorem sections_measurable (c : ℂ) {S : Set (Space d × Ω)} (hS : MeasurableSet S) :
    StronglyMeasurable fun x : Space d =>
      (indicatorConstLp 2 (measurable_prodMk_left hS : MeasurableSet (Prod.mk x ⁻¹' S))
        (measure_ne_top P _) c : Lp ℂ 2 P) := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty =>
    simp only [Set.preimage_empty, indicatorConstLp_empty]
    exact stronglyMeasurable_const
  | basic t ht =>
    obtain ⟨A, hA, B, hB, rfl⟩ := ht
    replace hA : MeasurableSet A := hA
    replace hB : MeasurableSet B := hB
    have : (fun x : Space d => (indicatorConstLp 2
        (measurable_prodMk_left (hA.prod hB) : MeasurableSet (Prod.mk x ⁻¹' (A ×ˢ B)))
        (measure_ne_top P _) c : Lp ℂ 2 P))
        = A.indicator fun _ => indicatorConstLp 2 hB (measure_ne_top P _) c := by
      ext1 x
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx]
    rw [this]
    exact stronglyMeasurable_const.indicator hA
  | compl t ht ih =>
    have : (fun x : Space d => (indicatorConstLp 2
        (measurable_prodMk_left ht.compl : MeasurableSet (Prod.mk x ⁻¹' tᶜ))
        (measure_ne_top P _) c : Lp ℂ 2 P))
        = fun x => indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) c
          - indicatorConstLp 2 (measurable_prodMk_left ht : MeasurableSet (Prod.mk x ⁻¹' t))
            (measure_ne_top P _) c := by
      ext1 x
      rw [eq_sub_iff_add_eq]
      rw [← indicatorConstLp_disjoint_union]
      · congr 1
        simp
      · exact disjoint_compl_left
    rw [this]
    exact stronglyMeasurable_const.sub ih
  | iUnion f hd hf ih =>
    have hpart : ∀ n : ℕ, StronglyMeasurable fun x : Space d =>
        (indicatorConstLp 2 (measurable_prodMk_left
          (MeasurableSet.iUnion fun i : Fin n => hf i) :
            MeasurableSet (Prod.mk x ⁻¹' (⋃ i : Fin n, f i))) (measure_ne_top P _) c : Lp ℂ 2 P) := by
      intro n
      induction n with
      | zero => simpa using stronglyMeasurable_const
      | succ n ihn =>
        have : (fun x : Space d => (indicatorConstLp 2 (measurable_prodMk_left
            (MeasurableSet.iUnion fun i : Fin (n + 1) => hf i) :
            MeasurableSet (Prod.mk x ⁻¹' (⋃ i : Fin (n + 1), f i))) (measure_ne_top P _) c : Lp ℂ 2 P))
            = fun x => indicatorConstLp 2 (measurable_prodMk_left
                (MeasurableSet.iUnion fun i : Fin n => hf i) :
                MeasurableSet (Prod.mk x ⁻¹' (⋃ i : Fin n, f i))) (measure_ne_top P _) c
              + indicatorConstLp 2 (measurable_prodMk_left (hf n) :
                MeasurableSet (Prod.mk x ⁻¹' (f n))) (measure_ne_top P _) c := by
          ext1 x
          rw [← indicatorConstLp_disjoint_union]
          · congr 1
            ext ω
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hi⟩
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · exact Or.inl ⟨j, by simpa using hi⟩
              · exact Or.inr (by simpa using hi)
            · rintro (⟨i, hi⟩ | h)
              · exact ⟨i.castSucc, by simpa using hi⟩
              · exact ⟨Fin.last n, by simpa using h⟩
          · refine Disjoint.preimage _ ?_
            rw [Set.disjoint_iUnion_left]
            exact fun i => hd (Nat.ne_of_lt i.2)
        rw [this]
        exact ihn.add (ih n)
    refine stronglyMeasurable_of_tendsto atTop hpart ?_
    rw [tendsto_pi_nhds]
    intro x
    refine tendsto_indicatorConstLp_set (by simp) ?_
    have hanti : Antitone fun n : ℕ => Prod.mk x ⁻¹' ((⋃ i, f i) \ ⋃ i : Fin n, f i) := by
      intro m n hmn
      refine Set.preimage_mono (Set.sdiff_subset_sdiff_right ?_)
      refine Set.iUnion_subset fun i => ?_
      exact Set.subset_iUnion (fun j : Fin n => f j) (Fin.castLE hmn i)
    have hlim := tendsto_measure_iInter_atTop (μ := P)
      (fun n => (measurable_prodMk_left ((MeasurableSet.iUnion hf).diff
        (MeasurableSet.iUnion fun i : Fin n => hf i))).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ n : ℕ, Prod.mk x ⁻¹' ((⋃ i, f i) \ ⋃ i : Fin n, f i)) = (∅ : Set Ω) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion,
        Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases h : ∃ i, (x, ω) ∈ f i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i + 1, fun h => h.2 ⟨⟨i, Nat.lt_succ_self i⟩, hi⟩⟩
      · exact ⟨0, fun h' => h h'.1⟩
    rw [hempty, measure_empty] at hlim
    refine hlim.congr fun n => congrArg P ?_
    ext ω
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_symmDiff, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h1, h2⟩
    · rintro (⟨⟨i, hi⟩, h2⟩ | h)
      · exact absurd ⟨i, hi⟩ h2
      · exact h

theorem shift_stronglyMeasurable (F : Lp ℂ 2 P) :
    StronglyMeasurable fun x : Space d => shift P x F := by
  refine Lp.induction (by simp) (motive := fun F : Lp ℂ 2 P =>
    StronglyMeasurable fun x : Space d => shift P x F) ?_ ?_ ?_ F
  · intro c s hs hμs
    have hS : MeasurableSet {p : Space d × Ω | (-p.1) +ᵥ p.2 ∈ s} :=
      (measurable_fst.neg.vadd measurable_snd) hs
    have := sections_measurable P c hS
    convert this using 1
    ext1 x
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact (Lp.indicatorConstLp_compMeasurePreserving hs hμs.ne c
      (measurePreserving_vadd (-x) P)).symm
  · intro f g hf hg _ h1 h2
    have : (fun x : Space d => shift P x (hf.toLp f + hg.toLp g))
        = fun x => shift P x (hf.toLp f) + shift P x (hg.toLp g) := by
      ext1 x; exact map_add _ _ _
    rw [this]
    exact h1.add h2
  · refine IsSeqClosed.isClosed fun Fn F hFn hF => ?_
    refine stronglyMeasurable_of_tendsto atTop hFn ?_
    rw [tendsto_pi_nhds]
    intro x
    exact ((shift P x).continuous.tendsto F).comp hF

end Meas
section Gram

open scoped SchwartzMap LineDeriv

variable {d : ℕ}

/-- The plane wave `x ↦ exp (i x·y)`. -/
noncomputable def wave (y x : Space d) : ℂ := Complex.exp (((inner ℝ x y : ℝ) : ℂ) * Complex.I)

theorem wave_norm (y x : Space d) : ‖wave y x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_cont : Continuous fun p : Space d × Space d => wave p.1 p.2 := by
  unfold wave; fun_prop

theorem wave_add (y x x' : Space d) : wave y (x + x') = wave y x * wave y x' := by
  simp only [wave, inner_add_left]; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem wave_conj (y x : Space d) : (starRingEnd ℂ) (wave y x) = wave y (-x) := by
  simp only [wave, inner_neg_left, ← Complex.exp_conj]; congr 1; simp

theorem wave_sub (y x x' : Space d) : wave y (x' - x) = (starRingEnd ℂ) (wave y x) * wave y x' := by
  rw [wave_conj, ← wave_add]; congr 1; abel

theorem wave_meas (y : Space d) : AEStronglyMeasurable (wave y) volume :=
  (wave_cont.comp (Continuous.prodMk_right y)).aestronglyMeasurable

/-- The transform `y ↦ ∫ g x exp (i x·y) dx`. -/
noncomputable def tr (g : 𝓢(Space d, ℂ)) (y : Space d) : ℂ := ∫ x, g x * wave y x

theorem phi_wave (g : 𝓢(Space d, ℂ)) (y t : Space d) :
    Phi (wave y) g t = wave y t * tr g y := by
  have : Phi (wave y) g t = ∫ x, (fun x => g x * wave y (x + t)) (x - t) := by
    simp [Phi]
  rw [this, integral_sub_right_eq_self (fun x => g x * wave y (x + t)) t, tr,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [wave_add]; ring

theorem phi_wave_zero (g : 𝓢(Space d, ℂ)) (y : Space d) : Phi (wave y) g 0 = tr g y := by
  rw [phi_wave]; simp [wave]

theorem tr_lineDeriv (g : 𝓢(Space d, ℂ)) (y v : Space d) :
    tr (∂_{v} g) y = -(Complex.I * ((inner ℝ v y : ℝ) : ℂ)) * tr g y := by
  have h1 := phi_fderiv (wave_meas y) (fun x => (wave_norm y x).le) g 0 v
  have h2 : Phi (wave y) g = fun t => wave y t * tr g y := by ext1 t; exact phi_wave g y t
  have h3 : HasFDerivAt (fun t : Space d => wave y t * tr g y)
      ((Complex.I * tr g y) • (Complex.ofRealCLM.comp (innerSL ℝ y))) 0 := by
    have h4 : HasFDerivAt (fun t : Space d => ((inner ℝ t y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ y)) 0 := by
      have : (fun t : Space d => ((inner ℝ t y : ℝ) : ℂ))
          = fun t => (Complex.ofRealCLM.comp (innerSL ℝ y)) t := by
        ext1 t; simp [real_inner_comm]
      rw [this]
      exact ContinuousLinearMap.hasFDerivAt _
    have h5 := ((h4.mul_const Complex.I).cexp).mul_const (tr g y)
    refine HasFDerivAt.congr_fderiv (f := fun t : Space d => wave y t * tr g y) h5 ?_
    ext v
    simp
    ring
  rw [h2, h3.fderiv, phi_wave_zero] at h1
  have h6 : ((Complex.I * tr g y) • (Complex.ofRealCLM.comp (innerSL ℝ y)) : Space d →L[ℝ] ℂ) v
      = Complex.I * tr g y * ((inner ℝ v y : ℝ) : ℂ) := by
    simp [real_inner_comm]
  rw [h6] at h1
  linear_combination h1

theorem tr_Lop (k : Space d) (g : 𝓢(Space d, ℂ)) (y : Space d) :
    tr (Lop k g) y = ((‖y‖ ^ 2 + 2 * inner ℝ k y : ℝ) : ℂ) * tr g y := by
  have hi : ∀ h : 𝓢(Space d, ℂ), Integrable fun x => h x * wave y x := by
    intro h
    simpa using phi_integrable (wave_meas y) (fun x => (wave_norm y x).le) h 0
  have h1 : tr (Lop k g) y = -(∑ i, tr (∂_{EuclideanSpace.basisFun (Fin d) ℝ i}
      (∂_{EuclideanSpace.basisFun (Fin d) ℝ i} g)) y) + (2 * Complex.I) * tr (∂_{k} g) y := by
    simp only [tr, Lop]
    rw [← integral_finsetSum _ (fun i _ => hi _), ← integral_neg, ← integral_const_mul,
      ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply,
        _root_.sum_apply, smul_eq_mul, add_mul, neg_mul, Finset.sum_mul, mul_assoc]
    · exact (integrable_finsetSum _ fun i _ => hi _).neg
    · exact (hi _).const_mul (2 * Complex.I)
  rw [h1]
  simp_rw [tr_lineDeriv]
  have h2 : ‖y‖ ^ 2 = ∑ i, (inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [EuclideanSpace.inner_single_left]
  have h3 : ∀ i, -(Complex.I * ((inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) y : ℝ) : ℂ))
      * (-(Complex.I * ((inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) y : ℝ) : ℂ)) * tr g y)
      = -(((inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) y) ^ 2 : ℝ) : ℂ) * tr g y := by
    intro i
    push_cast
    linear_combination (((inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) y : ℝ) : ℂ) ^ 2 * tr g y)
      * Complex.I_mul_I
  simp_rw [h3]
  rw [← Finset.sum_mul, h2]
  push_cast
  rw [Finset.sum_neg_distrib]
  linear_combination (-2 * ((inner ℝ k y : ℝ) : ℂ) * tr g y) * Complex.I_mul_I

theorem tr_cont (g : 𝓢(Space d, ℂ)) : Continuous (tr g) := by
  unfold tr
  refine continuous_of_dominated (bound := fun x => ‖g x‖) ?_ ?_ ?_ ?_
  · exact fun y => (g.continuous.aestronglyMeasurable).mul (wave_meas y)
  · exact fun y => Filter.Eventually.of_forall fun x => by simp [wave_norm]
  · exact (g.integrable).norm
  · exact Filter.Eventually.of_forall fun x =>
      continuous_const.mul (wave_cont.comp (Continuous.prodMk_left x))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

omit [IsScalarTower ℝ ℂ H] in
theorem phi_inner {a : Space d → H} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (g : 𝓢(Space d, ℂ)) (v : H) :
    inner ℂ (Phi a g 0) v = ∫ x, (starRingEnd ℂ) (g x) * inner ℂ (a x) v := by
  have hi := phi_integrable ha hb g 0
  rw [← inner_conj_symm, Phi, ← integral_inner hi, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [sub_zero, inner_smul_right, map_mul, inner_conj_symm]

omit [IsScalarTower ℝ ℂ H] in
theorem gram_one {a : Space d → H} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (m : Measure (Space d)) [IsFiniteMeasure m] (c : ℂ) (v : H)
    (hG : ∀ x, inner ℂ (a x) v = c * ∫ y, wave y (-x) ∂m) (g : 𝓢(Space d, ℂ)) :
    inner ℂ (Phi a g 0) v = c * ∫ y, (starRingEnd ℂ) (tr g y) ∂m := by
  rw [phi_inner ha hb]
  have hint : Integrable (Function.uncurry fun (x y : Space d) =>
      (starRingEnd ℂ) (g x * wave y x)) (volume.prod m) := by
    have h1 : Integrable (fun p : Space d × Space d => ‖g p.1‖) (volume.prod m) :=
      (g.integrable (μ := volume)).norm.comp_fst m
    refine Integrable.mono' h1 ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact Complex.continuous_conj.comp ((g.continuous.comp continuous_fst).mul
        (wave_cont.comp continuous_swap))
    · simp [Function.uncurry, wave_norm]
  calc ∫ x, (starRingEnd ℂ) (g x) * inner ℂ (a x) v
      = ∫ x, c * ∫ y, (starRingEnd ℂ) (g x * wave y x) ∂m := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hG, map_mul, wave_conj]
        rw [integral_const_mul]; ring
    _ = c * ∫ y, (∫ x, (starRingEnd ℂ) (g x * wave y x)) ∂m := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = _ := by simp only [integral_conj, tr]

omit [IsScalarTower ℝ ℂ H] in
theorem gram_two {a : Space d → H} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ x, ‖a x‖ ≤ M) (m : Measure (Space d)) [IsFiniteMeasure m] (c : ℂ)
    (hG : ∀ x x', inner ℂ (a x) (a x') = c * ∫ y, wave y (x' - x) ∂m) (g h : 𝓢(Space d, ℂ)) :
    inner ℂ (Phi a g 0) (Phi a h 0) = c * ∫ y, (starRingEnd ℂ) (tr g y) * tr h y ∂m := by
  rw [phi_inner ha hb]
  have hint : Integrable (Function.uncurry fun (p : Space d × Space d) (y : Space d) =>
      (starRingEnd ℂ) (g p.1 * wave y p.1) * (h p.2 * wave y p.2))
      ((volume.prod volume).prod m) := by
    have h1 : Integrable (fun p : (Space d × Space d) × Space d => ‖g p.1.1‖ * ‖h p.1.2‖)
        ((volume.prod volume).prod m) :=
      ((g.integrable (μ := volume)).norm.mul_prod (h.integrable (μ := volume)).norm).comp_fst m
    refine Integrable.mono' h1 ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_conj.comp ((g.continuous.comp
        (continuous_fst.comp continuous_fst)).mul (wave_cont.comp
          (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))).mul ?_
      exact (h.continuous.comp (continuous_snd.comp continuous_fst)).mul (wave_cont.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    · simp [Function.uncurry, wave_norm]
  have h2 : ∀ x, (starRingEnd ℂ) (g x) * inner ℂ (a x) (Phi a h 0)
      = ∫ x', c * ∫ y, (starRingEnd ℂ) (g x * wave y x) * (h x' * wave y x') ∂m := by
    intro x
    rw [Phi, ← integral_inner (phi_integrable ha hb h 0), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
    simp only [sub_zero, inner_smul_right, hG, wave_sub, map_mul]
    have : ∀ y, (starRingEnd ℂ) (g x) * (starRingEnd ℂ) (wave y x) * (h x' * wave y x')
        = ((starRingEnd ℂ) (g x) * h x') * ((starRingEnd ℂ) (wave y x) * wave y x') := by
      intro y; ring
    simp_rw [this]
    rw [integral_const_mul]; ring
  simp_rw [h2]
  rw [← integral_prod (f := fun p : Space d × Space d => c * ∫ y, (starRingEnd ℂ)
    (g p.1 * wave y p.1) * (h p.2 * wave y p.2) ∂m) (hint.integral_prod_left.const_mul c),
    integral_const_mul, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_prod_mul (fun x => (starRingEnd ℂ) (g x * wave y x)) (fun x => h x * wave y x),
    integral_conj]
  rfl

end Gram
section Shift

open scoped SchwartzMap LineDeriv

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
  [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [VAddInvariantMeasure (Space d) Ω P]

omit [IsProbabilityMeasure P] in
theorem shift_coe (x : Space d) (F : Lp ℂ 2 P) :
    shift P x F =ᵐ[P] fun ω => F ((-x) +ᵥ ω) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_vadd (-x) P)

omit [IsProbabilityMeasure P] in
theorem shift_shift (x y : Space d) (F : Lp ℂ 2 P) :
    shift P y (shift P x F) = shift P (x + y) F := by
  refine Lp.ext ?_
  have h1 := shift_coe P y (shift P x F)
  have h2 := (measurePreserving_vadd (-y) P).quasiMeasurePreserving.ae_eq_comp (shift_coe P x F)
  have h3 := shift_coe P (x + y) F
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  rw [h1, h3]
  simp only [Function.comp_apply] at h2
  rw [h2, vadd_vadd, neg_add]

omit [IsProbabilityMeasure P] in
theorem shift_zero (F : Lp ℂ 2 P) : shift P (0 : Space d) F = F := by
  refine Lp.ext ?_
  filter_upwards [shift_coe P (0 : Space d) F] with ω h1
  rw [h1]; simp

theorem shift_meas (F : Lp ℂ 2 P) :
    AEStronglyMeasurable (fun x : Space d => shift P x F) volume :=
  (shift_stronglyMeasurable P F).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem shift_bd (F : Lp ℂ 2 P) (x : Space d) : ‖shift P x F‖ ≤ ‖F‖ :=
  ((shift P x).norm_map F).le

omit [IsProbabilityMeasure P] in
theorem shift_phi (F : Lp ℂ 2 P) (g : 𝓢(Space d, ℂ)) (y : Space d) :
    shift P y (Phi (fun x : Space d => shift P x F) g 0) = Phi (fun x : Space d => shift P x F) g y := by
  have h := (shift P y).integral_comp_comm (μ := (volume : Measure (Space d)))
    (fun x : Space d => g (x - 0) • shift P x F)
  rw [Phi, ← h]
  simp only [map_smul, shift_shift, sub_zero]
  rw [Phi, ← integral_add_right_eq_self (fun x : Space d => g (x - y) • shift P x F) y]
  simp

theorem phi_isH2 (F : Lp ℂ 2 P) (g : 𝓢(Space d, ℂ)) :
    IsH2 d P (Phi (fun x : Space d => shift P x F) g 0) := by
  unfold IsH2
  simp_rw [shift_phi]
  exact_mod_cast phi_contDiff (shift_meas P F) (shift_bd P F) 2 g

theorem phi_freeOp (F : Lp ℂ 2 P) (k : Space d) (g : 𝓢(Space d, ℂ)) :
    freeOp P k (Phi (fun x : Space d => shift P x F) g 0)
      = Phi (fun x : Space d => shift P x F) (Lop k g) 0 := by
  unfold freeOp
  simp_rw [shift_phi]
  exact phi_Lop (shift_meas P F) (shift_bd P F) k g

theorem phi_bdd (F : Lp ℂ 2 P) (s : SimpleFunc Ω ℂ) (hs : (F : Ω → ℂ) =ᵐ[P] s)
    (g : 𝓢(Space d, ℂ)) :
    MemLp ((Phi (fun x : Space d => shift P x F) g 0 : Lp ℂ 2 P) : Ω → ℂ) ⊤ P := by
  obtain ⟨M, hM⟩ := s.exists_forall_norm_le
  set φ₀ : Ω → ℂ := fun ω => ∫ x : Space d, g x * s ((-x) +ᵥ ω) with hφ₀
  have hsm : Measurable fun p : Ω × Space d => s ((-p.2) +ᵥ p.1) :=
    s.measurable.comp (measurable_snd.neg.vadd measurable_fst)
  have hφm : StronglyMeasurable φ₀ := by
    have : StronglyMeasurable fun p : Ω × Space d => g p.2 * s ((-p.2) +ᵥ p.1) :=
      ((g.continuous.measurable.comp measurable_snd).mul hsm).stronglyMeasurable
    exact this.integral_prod_right'
  have hφb : ∀ ω, ‖φ₀ ω‖ ≤ ∫ x : Space d, ‖g x‖ * M := by
    intro ω
    refine norm_integral_le_of_norm_le ((g.integrable (μ := volume)).norm.mul_const M)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hφt : MemLp φ₀ ⊤ P :=
    memLp_top_of_bound hφm.aestronglyMeasurable _ (Filter.Eventually.of_forall hφb)
  have hφ2 : MemLp φ₀ 2 P := hφt.mono_exponent le_top
  have heq : Phi (fun x : Space d => shift P x F) g 0 = hφ2.toLp φ₀ := by
    refine ext_inner_left ℂ fun h => ?_
    have h1 : inner ℂ h (Phi (fun x : Space d => shift P x F) g 0)
        = ∫ x : Space d, ∫ ω, g x * s ((-x) +ᵥ ω) * (starRingEnd ℂ) (h ω) ∂P := by
      rw [Phi, ← integral_inner (phi_integrable (shift_meas P F) (shift_bd P F) g 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [sub_zero, inner_smul_right, L2.inner_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have h2 := (measurePreserving_vadd (-x) P).quasiMeasurePreserving.ae_eq_comp hs
      filter_upwards [shift_coe P x F, h2] with ω h3 h4
      simp only [Function.comp_apply] at h4
      rw [h3, h4, RCLike.inner_apply]
      ring
    have h2 : inner ℂ h (hφ2.toLp φ₀)
        = ∫ ω, (∫ x : Space d, g x * s ((-x) +ᵥ ω) * (starRingEnd ℂ) (h ω)) ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ2.coeFn_toLp] with ω h3
      rw [h3, RCLike.inner_apply, ← integral_mul_const]
    rw [h1, h2]
    refine integral_integral_swap ?_
    have hh : Integrable (fun ω => h ω) P := (Lp.memLp h).integrable (by norm_num)
    have h3 : Integrable (fun p : Space d × Ω => ‖g p.1‖ * ‖h p.2‖ * M) (volume.prod P) :=
      ((g.integrable (μ := volume)).norm.mul_prod hh.norm).mul_const M
    refine Integrable.mono' h3 ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((g.continuous.measurable.comp measurable_fst).mul
          (hsm.comp measurable_swap)).aestronglyMeasurable
      · exact Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable h).comp_snd
    · simp only [Function.uncurry, norm_mul, RCLike.norm_conj]
      have := hM ((-p.1) +ᵥ p.2)
      have h5 : ‖g p.1‖ * ‖s ((-p.1) +ᵥ p.2)‖ ≤ ‖g p.1‖ * M :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
      calc _ ≤ ‖g p.1‖ * M * ‖h p.2‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        _ = _ := by ring
  rw [heq]
  exact (memLp_congr_ae hφ2.coeFn_toLp).2 hφt

theorem phi_continuous (g : 𝓢(Space d, ℂ)) :
    Continuous fun F : Lp ℂ 2 P => Phi (fun x : Space d => shift P x F) g 0 := by
  refine LipschitzWith.continuous (K := ⟨∫ x : Space d, ‖g x‖, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun F G => ?_)
  rw [dist_eq_norm, dist_eq_norm, Phi, Phi, ← integral_sub
    (phi_integrable (shift_meas P F) (shift_bd P F) g 0)
    (phi_integrable (shift_meas P G) (shift_bd P G) g 0)]
  change _ ≤ (∫ x : Space d, ‖g x‖) * _
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((g.integrable (μ := volume)).norm.mul_const _)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [← smul_sub, ← map_sub, norm_smul, LinearIsometry.norm_map, sub_zero]

end Shift

section Branch

open scoped SchwartzMap LineDeriv

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
  [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [VAddInvariantMeasure (Space d) Ω P]

/-- The potential as an element of `L²(Ω)`. -/
noncomputable def VL (V : Ω → ℝ) (hV : MemLp V 2 P) : Lp ℂ 2 P :=
  (hV.ofReal (K := ℂ)).toLp (fun ω => (V ω : ℂ))

omit [IsProbabilityMeasure P] [AddAction (Space d) Ω] [MeasurableVAdd₂ (Space d) Ω]
  [VAddInvariantMeasure (Space d) Ω P] in
theorem VL_coe (V : Ω → ℝ) (hV : MemLp V 2 P) : VL P V hV =ᵐ[P] fun ω => (V ω : ℂ) :=
  MemLp.coeFn_toLp _

theorem branch_deriv {V : Ω → ℝ} (hV : MemLp V 2 P) (k : Space d)
    {δ : ℝ} {E : ℝ → ℝ} {ψ : ℝ → Lp ℂ 2 P} (hδ : 0 < δ) (hE : ContDiffOn ℝ 2 E (Set.Ico 0 δ))
    (hψ : ContDiffOn ℝ 2 ψ (Set.Ico 0 δ)) (hE0 : E 0 = 0) (hψ0 : ψ 0 = Lp.const 2 P (1 : ℂ))
    (heig : ∀ lam ∈ Set.Ico 0 δ, IsEigenpair P V k lam (E lam) (ψ lam)) :
    ∃ (u : Lp ℂ 2 P) (e : ℂ), ∀ φ : Lp ℂ 2 P, IsH2 d P φ → MemLp φ ⊤ P →
      inner ℂ (freeOp P k φ) u + inner ℂ φ (VL P V hV) = e * inner ℂ φ (Lp.const 2 P (1 : ℂ)) := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 δ := ⟨le_rfl, hδ⟩
  have dψ := ((hψ.differentiableOn (by simp)) 0 h0).hasDerivWithinAt
  have dE := ((hE.differentiableOn (by simp)) 0 h0).hasDerivWithinAt
  set u := derivWithin ψ (Set.Ico 0 δ) 0
  set e := derivWithin E (Set.Ico 0 δ) 0
  refine ⟨u, e, fun φ hφ hφb => ?_⟩
  have hw : MemLp (fun ω => φ ω * (V ω : ℂ)) 2 P := (hV.ofReal (K := ℂ)).mul hφb
  have hB : ∀ χ : Lp ℂ 2 P, ∫ ω, (starRingEnd ℂ) (φ ω) * (V ω : ℂ) * χ ω ∂P
      = inner ℂ (hw.toLp _) χ := by
    intro χ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with ω h1
    rw [h1, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hin : ∀ w : Lp ℂ 2 P, HasDerivWithinAt (fun lam => inner ℂ w (ψ lam)) (inner ℂ w u)
      (Set.Ico 0 δ) 0 := by
    intro w
    exact (((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt).comp_hasDerivWithinAt 0 dψ
  have dlam : HasDerivWithinAt (fun lam : ℝ => (lam : ℂ)) 1 (Set.Ico 0 δ) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).hasDerivWithinAt
  have dEc : HasDerivWithinAt (fun lam : ℝ => (E lam : ℂ)) (e : ℂ) (Set.Ico 0 δ) 0 :=
    dE.ofReal_comp
  have htot := ((hin (freeOp P k φ)).add (dlam.mul (hin (hw.toLp _)))).sub (dEc.mul (hin φ))
  have hzero : HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) 0 (Set.Ico 0 δ) 0 :=
    hasDerivWithinAt_const _ _ _
  have hzero' := hzero.congr (f₁ := (fun lam => inner ℂ (freeOp P k φ) (ψ lam))
      + (fun lam : ℝ => (lam : ℂ)) * (fun lam => inner ℂ (hw.toLp _) (ψ lam))
      - (fun lam : ℝ => (E lam : ℂ)) * fun lam => inner ℂ φ (ψ lam)) (fun lam hlam => by
      have := heig lam hlam φ hφ hφb
      rw [hB] at this
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      rw [this, sub_self]) (by
      have := heig 0 h0 φ hφ hφb
      rw [hB] at this
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      rw [this, sub_self])
  have huniq := UniqueDiffWithinAt.eq_deriv _ ((uniqueDiffOn_Ico 0 δ) 0 h0) htot hzero'
  rw [hE0, hψ0, ← hB] at huniq
  have hC : ∫ ω, (starRingEnd ℂ) (φ ω) * (V ω : ℂ) * (Lp.const 2 P (1 : ℂ)) ω ∂P
      = inner ℂ φ (VL P V hV) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [VL_coe P V hV, Lp.coeFn_const 2 P (1 : ℂ)] with ω h1 h2
    rw [h2, h1, RCLike.inner_apply]
    simp [mul_comm]
  rw [hC] at huniq
  simp only [Complex.ofReal_zero, zero_mul, add_zero, one_mul] at huniq
  linear_combination huniq

theorem branch_identity {V : Ω → ℝ} (hV : MemLp V 2 P) (k : Space d) (u : Lp ℂ 2 P) (e : ℂ)
    (h : ∀ φ : Lp ℂ 2 P, IsH2 d P φ → MemLp φ ⊤ P →
      inner ℂ (freeOp P k φ) u + inner ℂ φ (VL P V hV) = e * inner ℂ φ (Lp.const 2 P (1 : ℂ)))
    (g : 𝓢(Space d, ℂ)) (F : Lp ℂ 2 P) :
    inner ℂ (Phi (fun x : Space d => shift P x F) (Lop k g) 0) u
      + inner ℂ (Phi (fun x : Space d => shift P x F) g 0) (VL P V hV)
      = e * inner ℂ (Phi (fun x : Space d => shift P x F) g 0) (Lp.const 2 P (1 : ℂ)) := by
  refine DenseRange.induction_on (Lp.simpleFunc.denseRange (E := ℂ) (μ := P) (p := 2) (by simp))
    (p := fun F : Lp ℂ 2 P => inner ℂ (Phi (fun x : Space d => shift P x F) (Lop k g) 0) u
      + inner ℂ (Phi (fun x : Space d => shift P x F) g 0) (VL P V hV)
      = e * inner ℂ (Phi (fun x : Space d => shift P x F) g 0) (Lp.const 2 P (1 : ℂ))) F ?_ ?_
  · have h1 := phi_continuous P g
    have h2 := phi_continuous P (Lop k g)
    exact isClosed_eq ((h2.inner continuous_const).add (h1.inner continuous_const))
      (continuous_const.mul (h1.inner continuous_const))
  · intro s
    rw [← phi_freeOp]
    exact h _ (phi_isH2 P _ g)
      (phi_bdd P _ (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm g)

end Branch
section Final

open scoped SchwartzMap LineDeriv

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
  [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  [VAddInvariantMeasure (Space d) Ω P]

omit [IsProbabilityMeasure P] in
theorem cov_inner {V : Ω → ℝ} (hV : MemLp V 2 P) (m : Measure (Space d))
    (hcov : IsCovarianceFourier P V m) (x : Space d) :
    inner ℂ (shift P x (VL P V hV)) (VL P V hV)
      = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ y, wave y (-x) ∂m := by
  have h1 : inner ℂ (shift P x (VL P V hV)) (VL P V hV)
      = ((∫ ω, V ((-x) +ᵥ ω) * V ω ∂P : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    have h2 := (measurePreserving_vadd (-x) P).quasiMeasurePreserving.ae_eq_comp (VL_coe P V hV)
    filter_upwards [VL_coe P V hV, h2, shift_coe P x (VL P V hV)] with ω h3 h4 h5
    simp only [Function.comp_apply] at h4
    rw [h5, h4, h3, RCLike.inner_apply]
    simp [mul_comm]
  rw [h1, ← Complex.conj_ofReal, hcov x, map_mul, Complex.conj_ofReal, ← integral_conj]
  simp_rw [← wave_conj]
  rfl

omit [IsProbabilityMeasure P] in
theorem shift_const [IsProbabilityMeasure P] (x : Space d) :
    shift P x (Lp.const 2 P (1 : ℂ)) = Lp.const 2 P (1 : ℂ) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_vadd (-x) P).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_const 2 P (1 : ℂ))
  filter_upwards [shift_coe P x (Lp.const 2 P (1 : ℂ)), h2, Lp.coeFn_const 2 P (1 : ℂ)]
    with ω h3 h4 h5
  simp only [Function.comp_apply] at h4
  rw [h3, h4, h5]
  rfl

theorem key_ineq {V : Ω → ℝ} (hV : MemLp V 2 P) (hV0 : ∫ ω, V ω ∂P = 0)
    (m : Measure (Space d)) [IsFiniteMeasure m]
    (hcov : IsCovarianceFourier P V m) (k : Space d) (u : Lp ℂ 2 P) (e : ℂ)
    (h : ∀ φ : Lp ℂ 2 P, IsH2 d P φ → MemLp φ ⊤ P →
      inner ℂ (freeOp P k φ) u + inner ℂ φ (VL P V hV) = e * inner ℂ φ (Lp.const 2 P (1 : ℂ))) :
    ∃ K : ℝ, ∀ g : 𝓢(Space d, ℂ),
      ‖∫ y, (starRingEnd ℂ) (tr g y) ∂m‖ ^ 2 ≤ K * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m := by
  set c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹ with hc₀
  have hc₀p : 0 < c₀ := by positivity
  set W := VL P V hV with hW
  have ha := shift_meas (d := d) P W
  have hb := shift_bd (d := d) P W
  refine ⟨‖u‖ ^ 2 / c₀, fun g => ?_⟩
  have h1 := branch_identity P hV k u e h g W
  have h2 : inner ℂ (Phi (fun x : Space d => shift P x W) g 0) (Lp.const 2 P (1 : ℂ)) = 0 := by
    rw [phi_inner ha hb]
    have : ∀ x : Space d, inner ℂ (shift P x W) (Lp.const 2 P (1 : ℂ)) = 0 := by
      intro x
      rw [← shift_const P x, LinearIsometry.inner_map_map, L2.inner_def]
      have h3 : ∫ ω, inner ℂ (W ω) ((Lp.const 2 P (1 : ℂ)) ω) ∂P = ∫ ω, (V ω : ℂ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [VL_coe P V hV, Lp.coeFn_const 2 P (1 : ℂ)] with ω h3 h4
        rw [h4, hW, h3, RCLike.inner_apply]
        simp
      rw [h3, integral_complex_ofReal, hV0]; simp
    simp [this]
  have h3 := gram_one ha hb m (c₀ : ℂ) W (fun x => cov_inner P hV m hcov x) g
  have hG : ∀ x x' : Space d, inner ℂ (shift P x W) (shift P x' W)
      = (c₀ : ℂ) * ∫ y, wave y (x' - x) ∂m := by
    intro x x'
    have h4 : shift P x W = shift P x' (shift P (x - x') W) := by
      rw [shift_shift, sub_add_cancel]
    rw [h4, LinearIsometry.inner_map_map, cov_inner P hV m hcov, neg_sub]
  have h4 := gram_two ha hb m (c₀ : ℂ) hG (Lop k g) (Lop k g)
  rw [h2, mul_zero, h3] at h1
  set A := Phi (fun x : Space d => shift P x W) (Lop k g) 0 with hA
  set I1 := ∫ y, (starRingEnd ℂ) (tr g y) ∂m
  have h5 : ‖A‖ ^ 2 = c₀ * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m := by
    have h6 : ∀ y, (starRingEnd ℂ) (tr (Lop k g) y) * tr (Lop k g) y
        = ((‖tr (Lop k g) y‖ ^ 2 : ℝ) : ℂ) := by
      intro y; rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [h6] at h4
    rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h4
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_mul, ← h4, Complex.ofReal_pow]
    rfl
  have h6 : c₀ * ‖I1‖ ≤ ‖A‖ * ‖u‖ := by
    have h7 : (c₀ : ℂ) * I1 = - inner ℂ A u := by linear_combination h1
    have h8 : ‖(c₀ : ℂ) * I1‖ = c₀ * ‖I1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀p.le]
    rw [← h8, h7, norm_neg]
    exact norm_inner_le_norm A u
  have h7 : (c₀ * ‖I1‖) ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
  rw [mul_pow, mul_pow, h5] at h7
  have h8 : ‖I1‖ ^ 2 * c₀ ≤ ‖u‖ ^ 2 * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m := by
    have : c₀ * (‖I1‖ ^ 2 * c₀) ≤ c₀ * (‖u‖ ^ 2 * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m) := by
      linarith
    exact le_of_mul_le_mul_left this hc₀p
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀p]
  exact h8

/-- Every smooth compactly supported function is a transform. -/
theorem exists_tr {G : Space d → ℂ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) :
    ∃ g : 𝓢(Space d, ℂ), ∀ y, tr g y = G y := by
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : Space d => G ((2 * Real.pi) • y) :=
    hG.comp (contDiff_const_smul _)
  have h3 : HasCompactSupport fun y : Space d => G ((2 * Real.pi) • y) :=
    hc.comp_smul h2
  set H : 𝓢(Space d, ℂ) := h3.toSchwartzMap h1 with hH
  refine ⟨FourierTransform.fourier H, fun y => ?_⟩
  have h4 : FourierTransformInv.fourierInv (FourierTransform.fourier H) = H :=
    FourierTransform.fourierInv_fourier_eq H
  have h5 : (FourierTransformInv.fourierInv (FourierTransform.fourier H)) ((2 * Real.pi)⁻¹ • y)
      = G y := by
    rw [h4]
    change G ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • y)) = G y
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [← h5, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [wave, smul_eq_mul, inner_smul_right]
  rw [mul_comm]
  congr 3
  field_simp

theorem no_shell_mass (m : Measure (Space d)) [IsFiniteMeasure m] (k : Space d) (hk : k ≠ 0)
    (K : ℝ) (hK : ∀ g : 𝓢(Space d, ℂ),
      ‖∫ y, (starRingEnd ℂ) (tr g y) ∂m‖ ^ 2 ≤ K * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m)
    (c : ℝ) (hc : 0 < c)
    (hlim : Tendsto (fun ε : ℝ => ε⁻¹ *
        m.real (Metric.ball (-k) (‖k‖ + ε) \ Metric.ball (-k) (‖k‖ - ε))) (𝓝[>] 0) (𝓝 c)) :
    False := by
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  set sh : ℝ → Set (Space d) := fun ε =>
    Metric.ball (-k) (‖k‖ + ε) \ Metric.ball (-k) (‖k‖ - ε) with hsh
  have hshm : ∀ ε, MeasurableSet (sh ε) := fun ε => measurableSet_ball.diff measurableSet_ball
  have hmem : ∀ ε y, y ∈ sh ε ↔ ‖y + k‖ < ‖k‖ + ε ∧ ‖k‖ - ε ≤ ‖y + k‖ := by
    intro ε y; simp [hsh, dist_eq_norm]
  set p : Space d → ℝ := fun y => ‖y‖ ^ 2 + 2 * inner ℝ k y with hp
  have hpf : ∀ y, p y = (‖y + k‖ - ‖k‖) * (‖y + k‖ + ‖k‖) := by
    intro y
    have := norm_add_sq_real y k
    rw [real_inner_comm] at this
    simp only [hp]; linear_combination -this
  have hpsm : ContDiff ℝ (⊤ : ℕ∞) p :=
    (contDiff_norm_sq ℝ).add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hmain : ∀ ε : ℝ, 0 < ε → ε < ‖k‖ →
      (ε⁻¹ * m.real (sh ε)) ^ 2 ≤ |K| * (36 * ‖k‖ ^ 2) * m.real (sh (7 * ε)) := by
    intro ε hε hεk
    set η : ℝ := 3 * ‖k‖ * ε with hη
    have hη0 : 0 < η := by positivity
    set G : Space d → ℝ := fun y => χ (p y / η) with hG
    have hG0 : ∀ y, 0 ≤ G y := fun y => χ.nonneg
    have hG1 : ∀ y, G y ≤ 1 := fun y => χ.le_one
    have hGone : ∀ y ∈ sh ε, G y = 1 := by
      intro y hy
      rw [hmem] at hy
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hη0]
      change _ ≤ (1 : ℝ)
      rw [div_le_one hη0, hpf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y + k‖ + ‖k‖)]
      have h1 : |‖y + k‖ - ‖k‖| ≤ ε := abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      calc _ ≤ ε * (3 * ‖k‖) := by
            apply mul_le_mul h1 (by linarith [hy.1]) (by positivity) hε.le
        _ = η := by rw [hη]; ring
    have hGzero : ∀ y, 2 * η ≤ |p y| → G y = 0 := by
      intro y hy
      refine χ.zero_of_le_dist ?_
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hη0]
      change (2 : ℝ) ≤ _
      rwa [le_div_iff₀ hη0]
    have hGsh : ∀ y, |p y| < 2 * η → y ∈ sh (7 * ε) := by
      intro y hy
      rw [hmem]
      rw [hpf, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y + k‖ + ‖k‖)] at hy
      have h1 : |‖y + k‖ - ‖k‖| * ‖k‖ < (6 * ε) * ‖k‖ := by
        calc _ ≤ |‖y + k‖ - ‖k‖| * (‖y + k‖ + ‖k‖) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (y + k)]) (abs_nonneg _)
          _ < 2 * η := hy
          _ = _ := by rw [hη]; ring
      have h2 := abs_lt.1 (lt_of_mul_lt_mul_right h1 hk0.le)
      constructor <;> linarith [h2.1, h2.2]
    have hGsm : ContDiff ℝ (⊤ : ℕ∞) fun y => (G y : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (hpsm.div_const η))
    have hGc : HasCompactSupport fun y => (G y : ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (-k) (‖k‖ + 7 * ε)) ?_
      intro y hy
      have h1 : |p y| < 2 * η := by
        by_contra h
        exact hy (by simp [hGzero y (not_lt.1 h)])
      have h2 := (hmem _ _).1 (hGsh y h1)
      rw [mem_closedBall_iff_norm, sub_neg_eq_add]
      exact h2.1.le
    obtain ⟨g, hg⟩ := exists_tr hGsm hGc
    have h1 := hK g
    have hGcont : Continuous G := χ.continuous.comp (hpsm.continuous.div_const η)
    have h2 : ∫ y, (starRingEnd ℂ) (tr g y) ∂m = ((∫ y, G y ∂m : ℝ) : ℂ) := by
      simp_rw [hg, Complex.conj_ofReal]
      exact integral_complex_ofReal
    have hGi : Integrable G m := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hGcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (hG0 y)]; exact hG1 y
    have h3 : m.real (sh ε) ≤ ∫ y, G y ∂m := by
      rw [← integral_indicator_one (hshm ε)]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator (hshm ε)) hGi fun y => ?_
      by_cases hy : y ∈ sh ε
      · simp [hy, hGone y hy]
      · simpa [hy] using hG0 y
    have h4 : ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m ≤ (2 * η) ^ 2 * m.real (sh (7 * ε)) := by
      rw [← integral_indicator_one (hshm (7 * ε)), ← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => by positivity)
        (((integrable_const (1 : ℝ)).indicator (hshm _)).const_mul _)
        (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [tr_Lop, hg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (hG0 y)]
      change (|p y| * G y) ^ 2 ≤ _
      by_cases hy : |p y| < 2 * η
      · rw [Set.indicator_of_mem (hGsh y hy), Pi.one_apply, mul_one]
        refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hG0 y)) ?_ 2
        calc |p y| * G y ≤ |p y| * 1 := mul_le_mul_of_nonneg_left (hG1 y) (abs_nonneg _)
          _ ≤ 2 * η := by linarith
      · rw [hGzero y (not_lt.1 hy), mul_zero]
        have : 0 ≤ (sh (7 * ε)).indicator (1 : Space d → ℝ) y :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) y
        calc (0 : ℝ) ^ 2 = 0 := by norm_num
          _ ≤ _ := mul_nonneg (by positivity) this
    rw [h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h5 : (m.real (sh ε)) ^ 2 ≤ |K| * ((2 * η) ^ 2 * m.real (sh (7 * ε))) := by
      calc (m.real (sh ε)) ^ 2 ≤ (∫ y, G y ∂m) ^ 2 := pow_le_pow_left₀ measureReal_nonneg h3 2
        _ ≤ K * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m := h1
        _ ≤ |K| * ∫ y, ‖tr (Lop k g) y‖ ^ 2 ∂m :=
            mul_le_mul_of_nonneg_right (le_abs_self K)
              (integral_nonneg fun y => by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg K)
    rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := h5
      _ = _ := by rw [hη]; ring
  have h7 : Tendsto (fun ε : ℝ => 7 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => 7 * ε) (𝓝 0) (𝓝 (7 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε := hε
      simpa using this
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h8 : Tendsto (fun ε : ℝ => m.real (sh ε)) (𝓝[>] 0) (𝓝 0) := by
    have := hid.mul hlim
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : ε ≠ 0 := ne_of_gt hε
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h9 := (h8.comp h7).const_mul (|K| * (36 * ‖k‖ ^ 2))
  rw [mul_zero] at h9
  have h10 := hlim.pow 2
  have h11 : c ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto h10 h9 ?_
    filter_upwards [self_mem_nhdsWithin, (hid.eventually (gt_mem_nhds hk0))] with ε h1 h2
    exact hmain ε h1 h2
  have : 0 < c ^ 2 := by positivity
  linarith

end Final

end OMA.P_arxiv_2004_12025_c2

open OMA.P_arxiv_2004_12025_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025_c2.main := by
  intro d Ω _ _ _ P _ _ V Chat _ k hV hV0 hcov hk hlim hex
  obtain ⟨c, hc, hlim⟩ := hlim
  obtain ⟨δ, E, ψ, hδ, hE, hψ, hE0, hψ0, heig⟩ := hex
  obtain ⟨u, e, h⟩ := branch_deriv P hV k hδ hE hψ hE0 hψ0 heig
  obtain ⟨K, hK⟩ := key_ineq P hV hV0 Chat hcov k u e h
  exact no_shell_mass Chat k hk K hK c hc hlim
