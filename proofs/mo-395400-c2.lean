import OMAStatements.S_mo_395400_c2

open MeasureTheory Set OMA.S_mo_395400_c2
noncomputable section
namespace MomentDuality
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma integral_apply (x : (Lp ℝ 1 μ)) : (L1.integralCLM (μ := μ) (E := ℝ)) x = ∫ w, x w ∂μ := by
  rw [integral_eq _ (L1.integrable_coeFn x), L1.integral_eq]
  congr 1
  exact Lp.ext (Integrable.coeFn_toL1 _).symm

lemma monoI {x y : (Lp ℝ 1 μ)} (h : x ≤ y) : (L1.integralCLM (μ := μ) (E := ℝ)) x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) y := by
  rw [integral_apply, integral_apply]
  exact integral_mono_ae (L1.integrable_coeFn _) (L1.integrable_coeFn _) ((Lp.coeFn_le _ _).mpr h)

/- 将 f + C 与正部积分小于 d 的开凸集分离。
   分离常数为正，因此可以将泛函归一化，使其在非负函数上介于零与积分之间。 -/
lemma separate (f : (Lp ℝ 1 μ)) (C : PointedCone ℝ (Lp ℝ 1 μ)) (d : ℝ) (hd : 0 < d)
    (hl : d ∈ lowerBounds (dualValues f C)) :
    ∃ F : (Lp ℝ 1 μ) →L[ℝ] ℝ, d ≤ F f ∧ (∀ y ∈ C, 0 ≤ F y) ∧
      ∀ x : (Lp ℝ 1 μ), 0 ≤ x → 0 ≤ F x ∧ F x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) x := by
  let S : Set (Lp ℝ 1 μ) := {x | (L1.integralCLM (μ := μ) (E := ℝ)) (x ⊔ 0) < d}
  let T : Set (Lp ℝ 1 μ) := (fun y => f + y) '' (C : Set (Lp ℝ 1 μ))
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change (L1.integralCLM (μ := μ) (E := ℝ)) (x ⊔ 0) < d at hx
    change (L1.integralCLM (μ := μ) (E := ℝ)) (y ⊔ 0) < d at hy
    have hsm (r : ℝ) (hr : 0 ≤ r) (x y : (Lp ℝ 1 μ)) (h : x ≤ y) : r • x ≤ r • y := by
      rw [← Lp.coeFn_le] at h ⊢
      filter_upwards [h, Lp.coeFn_smul r x, Lp.coeFn_smul r y] with w hw ex ey
      rw [ex, ey]
      exact mul_le_mul_of_nonneg_left hw hr
    change (L1.integralCLM (μ := μ) (E := ℝ)) (_ ⊔ 0) < d
    refine lt_of_le_of_lt (monoI (y := a • (x ⊔ 0) + b • (y ⊔ 0)) (sup_le
      (add_le_add (hsm a ha _ _ le_sup_left) (hsm b hb _ _ le_sup_left)) ?_)) ?_
    · simpa using add_le_add (hsm a ha 0 (x ⊔ 0) le_sup_right) (hsm b hb 0 (y ⊔ 0) le_sup_right)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha'|ha'
    · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
    · rw [← ha', zero_add] at hab
      simpa [← ha', hab] using hy
  have ho : IsOpen S := isOpen_lt (((L1.integralCLM (μ := μ) (E := ℝ))).continuous.comp (continuous_id.sup continuous_const))
    continuous_const
  have ht : Convex ℝ T := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨_, C.convex hx hy ha hb hab, ?_⟩
    dsimp
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hdis : Disjoint S T := by
    rw [disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    exact (not_lt.mpr (hl (show (L1.integralCLM (μ := μ) (E := ℝ)) ((f+y) ⊔ 0) ∈ dualValues f C from
      ⟨y,hy,_,le_sup_right,le_sup_left,(integral_apply _).symm⟩))) hx
  obtain ⟨G,u,hG,hT⟩ := geometric_hahn_banach_open hs ho ht hdis
  have hu : 0 < u := by
    simpa using hG 0 (by change (L1.integralCLM (μ := μ) (E := ℝ)) ((0 : (Lp ℝ 1 μ)) ⊔ 0) < d; simpa using hd)
  let F : (Lp ℝ 1 μ) →L[ℝ] ℝ := (d/u) • G
  have fe (x : (Lp ℝ 1 μ)) : F x = d/u * G x := rfl
  have hF (x : (Lp ℝ 1 μ)) (hx : x ∈ S) : F x < d := by
    rw [fe]
    exact (mul_lt_mul_of_pos_left (hG x hx) (div_pos hd hu)).trans_eq (div_mul_cancel₀ d hu.ne')
  have hY (y : (Lp ℝ 1 μ)) (hy : y ∈ C) : d ≤ F (f+y) := by
    rw [fe]
    exact (div_mul_cancel₀ d hu.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hT _ ⟨y,hy,rfl⟩) (div_pos hd hu).le)
  have hf : d ≤ F f := by simpa using hY 0 C.zero_mem
  have bound (x : (Lp ℝ 1 μ)) : F x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) (x ⊔ 0) := by
    by_contra! h
    have hp : 0 < F x := lt_of_le_of_lt (by simpa using monoI (show (0 : (Lp ℝ 1 μ)) ≤ x ⊔ 0 from le_sup_right)) h
    let r := d / F x
    have hr : 0 < r := div_pos hd hp
    have he : r * F x = d := div_mul_cancel₀ d hp.ne'
    have hsx : r • x ∈ S := by
      change (L1.integralCLM (μ := μ) (E := ℝ)) ((r • x) ⊔ 0) < d
      have heq : (r • x) ⊔ 0 = r • (x ⊔ 0) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sup (r • x) 0, Lp.coeFn_smul r x,
          Lp.coeFn_smul r (x ⊔ 0), Lp.coeFn_sup x 0, Lp.coeFn_zero ℝ 1 μ] with w h1 h2 h3 h4 h5
        simp only [h1,h3,Pi.sup_apply,Pi.smul_apply,h2,h4,h5,Pi.zero_apply,smul_eq_mul
          ]
        change max (r * x w) 0 = r * max (x w) 0
        rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
      rw [heq,map_smul,smul_eq_mul]
      exact (mul_lt_mul_of_pos_left h hr).trans_eq he
    have := hF _ hsx
    rw [map_smul, smul_eq_mul, he] at this
    exact lt_irrefl _ this
  refine ⟨F,hf,?_,?_⟩
  · intro y hy
    by_contra! h
    have := hY _ (C.smul_mem (div_pos (show 0 < F f from hd.trans_le hf) (neg_pos.mpr h)).le hy)
    rw [map_add,map_smul,smul_eq_mul,div_neg,neg_mul,div_mul_cancel₀ _ h.ne] at this
    linarith
  · intro x hx
    exact ⟨by simpa [sup_eq_right.mpr (neg_nonpos.mpr hx)] using bound (-x),
      by simpa [sup_eq_left.mpr hx] using bound x⟩

lemma pairing {Q : Ω → ℝ} (hm : AEStronglyMeasurable Q μ)
    (hb : ∀ᵐ w ∂μ, Q w ∈ Icc (0 : ℝ) 1) :
    ∃ P : (Lp ℝ 1 μ) →L[ℝ] ℝ, (∀ x, P x = payoff Q x) ∧
      ∀ x : (Lp ℝ 1 μ), 0 ≤ x → 0 ≤ P x ∧ P x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) x := by
  have hn : ∀ᵐ w ∂μ, ‖Q w‖ ≤ 1 := by
    filter_upwards [hb] with w hw
    simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hi (x : (Lp ℝ 1 μ)) := (L1.integrable_coeFn x).mul_bdd hm hn
  let L : (Lp ℝ 1 μ) →ₗ[ℝ] ℝ :=
    { toFun := payoff Q
      map_add' := by
        intro x y
        unfold payoff
        rw [← integral_add (hi x) (hi y)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add x y] with w hw
        simp only [hw,Pi.add_apply,add_mul]
      map_smul' := by
        intro r x
        change payoff Q (r • x) = r * payoff Q x
        unfold payoff
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r x] with w hw
        simp [hw,mul_assoc] }
  have hL (x : (Lp ℝ 1 μ)) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul,L1.norm_eq_integral_norm]
    refine (norm_integral_le_integral_norm (fun w => x w * Q w)).trans
      (integral_mono_ae (hi x).norm (L1.integrable_coeFn x).norm ?_)
    filter_upwards [hn] with w hw
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hw
  refine ⟨L.mkContinuous 1 hL, fun _ => rfl, ?_⟩
  intro x hx
  change 0 ≤ payoff Q x ∧ payoff Q x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) x
  rw [integral_apply]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hb,(Lp.coeFn_nonneg _).mpr hx] with w hw hw'
    exact mul_nonneg hw' hw.1
  · apply integral_mono_ae (hi x) (L1.integrable_coeFn x)
    filter_upwards [hb,(Lp.coeFn_nonneg _).mpr hx] with w hw hw'
    exact mul_le_of_le_one_right hw' hw.2

variable [IsProbabilityMeasure μ]

lemma inclusion : ∃ J : (Lp ℝ 2 μ) →L[ℝ] (Lp ℝ 1 μ), ∀ x, ⇑(J x) =ᵐ[μ] ⇑x := by
  have hm (x : (Lp ℝ 2 μ)) : MemLp x 1 μ := (Lp.memLp x).mono_exponent (by norm_num)
  let j (x : (Lp ℝ 2 μ)) : (Lp ℝ 1 μ) := (hm x).toLp x
  have hj (x : (Lp ℝ 2 μ)) : ⇑(j x) =ᵐ[μ] ⇑x := (hm x).coeFn_toLp
  let L : (Lp ℝ 2 μ) →ₗ[ℝ] (Lp ℝ 1 μ) :=
    { toFun := j
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hj (x+y),Lp.coeFn_add x y,Lp.coeFn_add (j x) (j y),hj x,hj y] with w a b c d e
        simp only [a,b,c,d,e,Pi.add_apply]
      map_smul' := by
        intro r x
        change j (r • x) = r • j x
        apply Lp.ext
        filter_upwards [hj (r • x),Lp.coeFn_smul r x,Lp.coeFn_smul r (j x),hj x] with w a b c d
        simp [a,b,c,d] }
  have hL (x : (Lp ℝ 2 μ)) : ‖L x‖ ≤ 1 * ‖x‖ := by
    change ‖j x‖ ≤ 1 * ‖x‖
    rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hj x)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable x))
  exact ⟨L.mkContinuous 1 hL,hj⟩

/- 将泛函限制到 L²，利用 Riesz 表示和示性函数检验得到箱约束。
   再利用简单函数的稠密性将积分表示推广到整个 L¹。 -/
lemma represent (F : (Lp ℝ 1 μ) →L[ℝ] ℝ) (hF : ∀ x : (Lp ℝ 1 μ), 0 ≤ x → 0 ≤ F x ∧ F x ≤ (L1.integralCLM (μ := μ) (E := ℝ)) x) :
    ∃ Q : Ω → ℝ, AEStronglyMeasurable Q μ ∧ (∀ᵐ w ∂μ, Q w ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : (Lp ℝ 1 μ), F x = payoff Q x := by
  obtain ⟨J,hJ⟩ := inclusion (μ := μ)
  let q : (Lp ℝ 2 μ) := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (F.comp J)
  have hq (x : (Lp ℝ 2 μ)) : F (J x) = inner ℝ q x :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := F.comp J)).symm
  have hi : Integrable q μ := ((Lp.memLp q).mono_exponent (show 1 ≤ (2 : ENNReal) by norm_num)).integrable le_rfl
  have test (s : Set Ω) (hs : MeasurableSet s) (hμ : μ s < ⊤) :
      0 ≤ (∫ w in s, q w ∂μ) ∧ (∫ w in s, q w ∂μ) ≤ ∫ _ in s, (1 : ℝ) ∂μ := by
    let x : (Lp ℝ 2 μ) := indicatorConstLp 2 hs hμ.ne (1 : ℝ)
    have he : ⇑(J x) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) :=
      (hJ x).trans indicatorConstLp_coeFn
    have hx : 0 ≤ J x := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [he] with w hw
      rw [hw]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h := hF _ hx
    rw [hq, real_inner_comm, L2.inner_indicatorConstLp_one hs hμ.ne,
      integral_apply, integral_congr_ae he, integral_indicator hs] at h
    exact h
  have hl : (fun _ => (0 : ℝ)) ≤ᵐ[μ] ⇑q := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) hi
    intro s hs hμ
    simpa using (test s hs hμ).1
  have hu : ⇑q ≤ᵐ[μ] (fun _ => (1 : ℝ)) :=
    ae_le_of_forall_setIntegral_le hi (integrable_const _) (fun s hs hμ => (test s hs hμ).2)
  have hb : ∀ᵐ w ∂μ, q w ∈ Icc (0 : ℝ) 1 := hl.and hu
  obtain ⟨P,hP,_⟩ := pairing (Lp.aestronglyMeasurable q) hb
  refine ⟨q,Lp.aestronglyMeasurable q,hb,fun x => Eq.trans ?_ (hP x)⟩
  refine Lp.induction (by simp) (fun z : (Lp ℝ 1 μ) => F z = P z) ?_ ?_ (isClosed_eq F.continuous P.continuous) x
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let y : (Lp ℝ 2 μ) := indicatorConstLp 2 hs hμ.ne c
    have he : indicatorConstLp 1 hs hμ.ne c = J y := by
      apply Lp.ext
      exact indicatorConstLp_coeFn.trans ((hJ y).trans indicatorConstLp_coeFn).symm
    rw [he,hq,L2.inner_def,hP]
    apply integral_congr_ae
    filter_upwards [hJ y] with w hw
    simp [hw]
  · intro a b ha hb _ h1 h2
    rw [map_add,map_add,h1,h2]

omit [IsProbabilityMeasure μ] in
lemma weak (f : (Lp ℝ 1 μ)) (C : PointedCone ℝ (Lp ℝ 1 μ)) {Q : Ω → ℝ} (h : feasible C Q) :
    payoff Q f ∈ lowerBounds (dualValues f C) := by
  obtain ⟨P,hP,hb⟩ := pairing h.1 h.2.1
  rintro _ ⟨y,hy,z,hz,hzy,rfl⟩
  have h1 := (hb (z - (f+y)) (sub_nonneg.mpr hzy)).1
  rw [map_sub,map_add] at h1
  rw [← hP, ← integral_apply]
  have h2 : 0 ≤ P y := by rw [hP]; exact h.2.2 y hy
  exact (le_add_of_nonneg_right h2).trans ((sub_nonneg.mp h1).trans (hb z hz).2)

lemma solve (f : (Lp ℝ 1 μ)) (C : PointedCone ℝ (Lp ℝ 1 μ)) :
    ∃ Q, feasible C Q ∧ (∀ R, feasible C R → payoff R f ≤ payoff Q f) ∧
        IsGLB (dualValues f C) (payoff Q f) := by
  let D := dualValues f C
  have hn : D.Nonempty :=
    ⟨_,0,C.zero_mem,(f + 0) ⊔ 0,le_sup_right,le_sup_left,rfl⟩
  have hz : feasible C (fun _ => 0) := by
    refine ⟨aestronglyMeasurable_const,Filter.Eventually.of_forall (fun _ => ⟨le_rfl,zero_le_one⟩),?_⟩
    intro y _
    simp [payoff]
  have hg : IsGLB D (sInf D) := isGLB_csInf hn ⟨_,weak f C hz⟩
  suffices h : ∃ Q, feasible C Q ∧ sInf D ≤ payoff Q f by
    obtain ⟨Q,hQ,he⟩ := h
    refine ⟨Q,hQ,fun R hR => (hg.2 (weak f C hR)).trans he,weak f C hQ,?_⟩
    exact fun _ h => (hg.2 h).trans he
  by_cases hd : 0 < sInf D
  · obtain ⟨F,hf,hy,hb⟩ := separate f C _ hd hg.1
    obtain ⟨Q,hm,hq,hF⟩ := represent F hb
    exact ⟨Q,⟨hm,hq,fun y h => (hy y h).trans_eq (hF y)⟩,hf.trans_eq (hF f)⟩
  · exact ⟨_,hz,by simpa [payoff] using le_of_not_gt hd⟩

end MomentDuality
end

theorem OMA.solution : type_of% @OMA.S_mo_395400_c2.main := by
  intro Ω m μ hμ f C
  exact MomentDuality.solve f C
