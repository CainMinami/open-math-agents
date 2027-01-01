import OMAStatements.S_mo_408526_c2

open MeasureTheory Filter Set Topology OMA.S_mo_408526_c2
open scoped BoundedContinuousFunction ENNReal

namespace ProductLaw

abbrev Triple := ℝ × ℝ × ℝ
abbrev DataSet := PairLaw × PairLaw × PairLaw × ProbabilityMeasure ℝ
abbrev PairTest := (ℝ × ℝ) →ᵇ ℝ
abbrev Tests := PairTest × PairTest × PairTest × (ℝ →ᵇ ℝ)

def xy (w : Triple) := (w.1, w.2.1)
def xz (w : Triple) := (w.1, w.2.2)

lemma cxy : Continuous xy := continuous_fst.prodMk continuous_snd.fst
lemma cxz : Continuous xz := continuous_fst.prodMk continuous_snd.snd
lemma cxyz : Continuous xyz := by unfold xyz; fun_prop

noncomputable def laws (μ : Joint) : DataSet :=
  (μ.map cxy.measurable.aemeasurable, μ.map cxz.measurable.aemeasurable,
    μ.map measurable_snd.aemeasurable, μ.map cxyz.measurable.aemeasurable)

lemma laws_continuous : Continuous laws :=
  (ProbabilityMeasure.continuous_map cxy).prodMk
    ((ProbabilityMeasure.continuous_map cxz).prodMk
      ((ProbabilityMeasure.continuous_map continuous_snd).prodMk
        (ProbabilityMeasure.continuous_map cxyz)))

lemma laws_eq (μ : Joint) (P Q R : PairLaw) (ν : ProbabilityMeasure ℝ) :
    laws μ = (P, Q, R, ν) ↔
      HasPairs P Q R μ ∧ (μ : Measure Triple).map xyz = (ν : Measure ℝ) := by
  simp only [laws, Prod.mk.injEq, HasPairs, ← ProbabilityMeasure.toMeasure_injective.eq_iff,
    ProbabilityMeasure.toMeasure_map, and_assoc]
  rfl

/- 二元边缘的弱收敛保证三元联合分布族的一致紧性，故四个推前分布的极限能同时实现。 -/
lemma tight_pairs {p : ℕ → PairLaw} {p₀ : PairLaw} (h : Tendsto p atTop (𝓝 p₀)) :
    IsTightMeasureSet {((ν : PairLaw) : Measure (ℝ × ℝ)) | ν ∈ range p} :=
  isTightMeasureSet_of_isCompact_closure
    (h.isCompact_insert_range.closure_of_subset (subset_insert _ _))

lemma compact_joints (m : ℕ → Joint) (d : DataSet)
    (h : Tendsto (fun n => laws (m n)) atTop (𝓝 d)) :
    IsCompact (closure (range m)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply ((tight_pairs h.fst_nhds).map continuous_fst).subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨(laws (m n)).1, ⟨n, rfl⟩, rfl⟩, ?_⟩
    change (((m n : Measure Triple).map xy).map Prod.fst) = (m n : Measure Triple).map Prod.fst
    exact Measure.map_map measurable_fst cxy.measurable
  · apply (tight_pairs h.snd_nhds.snd_nhds.fst_nhds).subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(laws (m n)).2.2.1, ⟨n, rfl⟩, rfl⟩

lemma realize_closure {d : DataSet} (h : d ∈ closure (range laws)) :
    ∃ μ : Joint, laws μ = d := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp h
  choose m hm using hs
  have h' : Tendsto (fun n => laws (m n)) atTop (𝓝 d) := by
    simpa only [hm] using hlim
  obtain ⟨μ, _, φ, hφ, hμ⟩ := (compact_joints m d h').tendsto_subseq
    (x := m) (fun n => subset_closure (mem_range_self n))
  exact ⟨μ, tendsto_nhds_unique (laws_continuous.continuousAt.tendsto.comp hμ)
    (h'.comp hφ.tendsto_atTop)⟩

noncomputable def score (d : DataSet) (t : Tests) : ℝ :=
  (∫ p, t.1 p ∂(d.1 : Measure (ℝ × ℝ))) +
  (∫ p, t.2.1 p ∂(d.2.1 : Measure (ℝ × ℝ))) +
  (∫ p, t.2.2.1 p ∂(d.2.2.1 : Measure (ℝ × ℝ))) +
  (∫ x, t.2.2.2 x ∂(d.2.2.2 : Measure ℝ))

noncomputable def payoff (t : Tests) (w : Triple) : ℝ :=
  t.1 (xy w) + t.2.1 (xz w) + t.2.2.1 w.2 + t.2.2.2 (xyz w)

lemma payoff_formula (μ : Joint) (t : Tests) :
    Integrable (payoff t) (μ : Measure Triple) ∧
      score (laws μ) t = ∫ w, payoff t w ∂(μ : Measure Triple) := by
  have h₁ := (t.1.integrable ((μ : Measure Triple).map xy)).comp_measurable cxy.measurable
  have h₂ := (t.2.1.integrable ((μ : Measure Triple).map xz)).comp_measurable cxz.measurable
  have h₃ := (t.2.2.1.integrable ((μ : Measure Triple).map Prod.snd)).comp_measurable measurable_snd
  have h₄ := (t.2.2.2.integrable ((μ : Measure Triple).map xyz)).comp_measurable cxyz.measurable
  refine ⟨((h₁.add h₂).add h₃).add h₄, ?_⟩
  simp only [score, laws, ProbabilityMeasure.toMeasure_map]
  rw [integral_map cxy.measurable.aemeasurable t.1.continuous.aestronglyMeasurable,
    integral_map cxz.measurable.aemeasurable t.2.1.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable t.2.2.1.continuous.aestronglyMeasurable,
    integral_map cxyz.measurable.aemeasurable t.2.2.2.continuous.aestronglyMeasurable]
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄
  rw [← integral_add' h₁ h₂, ← integral_add' (h₁.add h₂) h₃,
    ← integral_add' ((h₁.add h₂).add h₃) h₄]
  rfl

lemma score_laws (μ : Joint) (t : Tests) :
    score (laws μ) t = ∫ w, payoff t w ∂(μ : Measure Triple) :=
  (payoff_formula μ t).2

/- 将四个分布嵌入测试函数空间的代数对偶，赋予逐点收敛拓扑。 -/
abbrev pairing : (Tests →ₗ[ℝ] ℝ) →ₗ[ℝ] Tests →ₗ[ℝ] ℝ := LinearMap.id
abbrev W := WeakBilin pairing

noncomputable def embed (d : DataSet) : W :=
  show Tests →ₗ[ℝ] ℝ from
    { toFun := score d
      map_add' := by
        intro t u
        simp [score, integral_add, BoundedContinuousFunction.integrable]
        ring
      map_smul' := by
        intro a t
        simp [score, integral_const_mul, mul_add] }

lemma embed_convex : Convex ℝ (range (embed ∘ laws)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  let m : Joint :=
    ⟨ENNReal.ofReal a • (μ : Measure Triple) + ENNReal.ofReal b • (ν : Measure Triple),
      ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩⟩
  refine ⟨m, ?_⟩
  change (embed (laws m) : Tests →ₗ[ℝ] ℝ) =
    a • (embed (laws μ) : Tests →ₗ[ℝ] ℝ) + b • (embed (laws ν) : Tests →ₗ[ℝ] ℝ)
  apply LinearMap.ext
  intro t
  change score (laws m) t = a • score (laws μ) t + b • score (laws ν) t
  rw [score_laws, score_laws, score_laws]
  change (∫ w, payoff t w ∂(ENNReal.ofReal a • (μ : Measure Triple) +
    ENNReal.ofReal b • (ν : Measure Triple))) = _
  rw [integral_add_measure ((payoff_formula μ t).1.smul_measure ENNReal.ofReal_ne_top)
    ((payoff_formula ν t).1.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

lemma tendsto_laws {l : Filter Joint} {d : DataSet}
    (h : Tendsto (embed ∘ laws) l (𝓝 (embed d))) : Tendsto laws l (𝓝 d) := by
  have H (t : Tests) : Tendsto (fun μ => score (laws μ) t) l (𝓝 (score d t)) :=
    ((WeakBilin.eval_continuous pairing t).tendsto _).comp h
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa [score, laws] using H (f, 0, 0, 0)
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    simpa [score, laws] using H (0, g, 0, 0)
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa [score, laws] using H (0, 0, f, 0)
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro k
    simpa [score, laws] using H (0, 0, 0, k)

lemma realize_embed {d : DataSet} (h : embed d ∈ closure (range (embed ∘ laws))) :
    ∃ μ : Joint, laws μ = d := by
  let l := comap (embed ∘ laws) (𝓝 (embed d))
  have : l.NeBot := by
    apply comap_neBot
    intro U hU
    obtain ⟨_, h₁, μ, rfl⟩ := mem_closure_iff_nhds.mp h U hU
    exact ⟨μ, h₁⟩
  have ht : Tendsto (embed ∘ laws) l (𝓝 (embed d)) := tendsto_comap
  exact realize_closure (mem_closure_of_tendsto (tendsto_laws ht)
    (Eventually.of_forall fun μ => mem_range_self μ))

/- 若四个分布不能同时实现，分离泛函给出一组测试函数。
在每个点质量上代入分离不等式，就得到了逐点上界。 -/
lemma tests_iff (P Q R : PairLaw) (ν : ProbabilityMeasure ℝ) :
    PassesTests P Q R ν ↔
      ∃ μ : Joint, HasPairs P Q R μ ∧ (μ : Measure Triple).map xyz = (ν : Measure ℝ) := by
  constructor
  · intro ht
    suffices embed (P, Q, R, ν) ∈ closure (range (embed ∘ laws)) by
      obtain ⟨μ, hμ⟩ := realize_embed this
      exact ⟨μ, (laws_eq μ P Q R ν).mp hμ⟩
    by_contra h
    obtain ⟨L, c, hL, hc⟩ :=
      geometric_hahn_banach_closed_point embed_convex.closure isClosed_closure h
    obtain ⟨t, rfl⟩ := LinearMap.dualEmbedding_surjective pairing L
    change c < score (P, Q, R, ν) t at hc
    refine (not_le_of_gt hc) (ht t.1 t.2.1 t.2.2.1 t.2.2.2 c ?_)
    intro x y z
    let w : Triple := (x, y, z)
    let δ : Joint := ⟨Measure.dirac w, inferInstance⟩
    have hh := hL _ (subset_closure (mem_range_self δ))
    change score (laws δ) t < c at hh
    rw [score_laws] at hh
    change (∫ u, payoff t u ∂Measure.dirac w) < c at hh
    rw [integral_dirac] at hh
    exact hh.le
  · rintro ⟨μ, hμ⟩ f g j k c hc
    change score (P, Q, R, ν) (f, g, j, k) ≤ c
    rw [← (laws_eq μ P Q R ν).mpr hμ, score_laws]
    calc
      _ ≤ ∫ _ : Triple, c ∂(μ : Measure Triple) :=
        integral_mono (payoff_formula μ (f, g, j, k)).1 (integrable_const c)
          (fun w => hc w.1 w.2.1 w.2.2)
      _ = c := by simp

lemma product_mean (μ : Joint) :
    (∫ x, x ∂(μ : Measure Triple).map xyz) = ∫ w, xyz w ∂(μ : Measure Triple) :=
  integral_map cxyz.measurable.aemeasurable measurable_id.aestronglyMeasurable

lemma means_eq (P Q R : PairLaw) : jointMeans P Q R = testMeans P Q R := by
  ext v
  constructor
  · rintro ⟨μ, hp, hi, rfl⟩
    let ν := μ.map cxyz.measurable.aemeasurable
    refine ⟨ν, (tests_iff P Q R ν).mpr ⟨μ, hp, rfl⟩, ?_, ?_⟩
    · exact (integrable_map_measure measurable_id.aestronglyMeasurable
        cxyz.measurable.aemeasurable).mpr hi
    · exact congrArg (fun r : ℝ => (r : EReal)) (product_mean μ).symm
  · rintro ⟨ν, ht, hi, rfl⟩
    obtain ⟨μ, hp, hν⟩ := (tests_iff P Q R ν).mp ht
    rw [← hν] at hi ⊢
    refine ⟨μ, hp, hi.comp_measurable cxyz.measurable, ?_⟩
    exact congrArg (fun r : ℝ => (r : EReal)) (product_mean μ)

end ProductLaw

theorem OMA.solution : type_of% @OMA.S_mo_408526_c2.main := by
  intro P Q R
  refine ⟨ProductLaw.tests_iff P Q R, ?_⟩
  rw [ProductLaw.means_eq]
  exact ⟨isGLB_sInf _, isLUB_sSup _⟩
