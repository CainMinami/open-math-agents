import OMAStatements.S_mo_408526_c2

section

open MeasureTheory Filter Set Topology OMA.S_mo_408526_c2
open scoped BoundedContinuousFunction ENNReal

namespace ProductLaw

abbrev Triple := ℝ × ℝ × ℝ
abbrev DataSet := PairLaw × PairLaw × PairLaw × ProbabilityMeasure ℝ
abbrev PairTest := (ℝ × ℝ) →ᵇ ℝ
abbrev Tests := PairTest × PairTest × PairTest × (ℝ →ᵇ ℝ)

def xy : C(Triple, ℝ × ℝ) := ⟨fun w => (w.1, w.2.1), by fun_prop⟩
def xz : C(Triple, ℝ × ℝ) := ⟨fun w => (w.1, w.2.2), by fun_prop⟩
noncomputable def prod3 : C(Triple, ℝ) := ⟨xyz, by unfold xyz; fun_prop⟩

noncomputable def laws (μ : Joint) : DataSet :=
  (μ.map xy.continuous.aemeasurable, μ.map xz.continuous.aemeasurable,
    μ.map measurable_snd.aemeasurable, μ.map prod3.continuous.aemeasurable)

lemma laws_continuous : Continuous laws :=
  (ProbabilityMeasure.continuous_map xy.continuous).prodMk
    ((ProbabilityMeasure.continuous_map xz.continuous).prodMk
      ((ProbabilityMeasure.continuous_map continuous_snd).prodMk
        (ProbabilityMeasure.continuous_map prod3.continuous)))

lemma laws_eq (μ : Joint) (P Q R : PairLaw) (ν : ProbabilityMeasure ℝ) :
    laws μ = (P, Q, R, ν) ↔
      HasPairs P Q R μ ∧ (μ : Measure Triple).map xyz = (ν : Measure ℝ) := by
  simp only [HasPairs, and_assoc, Prod.ext_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  rfl

noncomputable def I {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) : (X →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.integrable _) (g.integrable _)
  map_smul' c f := integral_smul c f

/- 将四个分布嵌入测试函数空间的代数对偶，赋予逐点收敛拓扑。 -/
noncomputable def score (d : DataSet) : Tests →ₗ[ℝ] ℝ :=
  (I d.1).coprod ((I d.2.1).coprod ((I d.2.2.1).coprod (I d.2.2.2)))

noncomputable def payoff (t : Tests) : Triple →ᵇ ℝ :=
  t.1.compContinuous xy + t.2.1.compContinuous xz + t.2.2.1.compContinuous .snd +
    t.2.2.2.compContinuous prod3

lemma score_laws (μ : Joint) (t : Tests) : score (laws μ) t = ∫ w, payoff t w ∂μ := by
  change _ = I μ (payoff t)
  simp only [payoff, map_add, add_assoc]
  simp (disch := fun_prop) [score, laws, I, integral_map]

abbrev pairing : (Tests →ₗ[ℝ] ℝ) →ₗ[ℝ] Tests →ₗ[ℝ] ℝ := LinearMap.id
noncomputable def embed : DataSet → WeakBilin pairing := score

lemma embed_convex : Convex ℝ (range (embed ∘ laws)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  let m : Joint := ⟨ENNReal.ofReal a • (μ : Measure Triple) + ENNReal.ofReal b • (ν : Measure Triple),
    ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩⟩
  refine ⟨m, LinearMap.ext fun t => ?_⟩
  change score (laws m) t = a * score (laws μ) t + b * score (laws ν) t
  simp only [score_laws]
  refine (integral_add_measure (((payoff t).integrable _).smul_measure ENNReal.ofReal_ne_top)
    (((payoff t).integrable _).smul_measure ENNReal.ofReal_ne_top)).trans ?_
  simp [ha, hb]

lemma tendsto_laws {l : Filter Joint} {d : DataSet}
    (h : Tendsto (embed ∘ laws) l (𝓝 (embed d))) : Tendsto laws l (𝓝 d) := by
  have H (t : Tests) : Tendsto (fun μ => score (laws μ) t) l (𝓝 (score d t)) :=
    ((WeakBilin.eval_continuous pairing t).tendsto _).comp h
  refine .prodMk_nhds ?_ (.prodMk_nhds ?_ (.prodMk_nhds ?_ ?_)) <;>
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  · simpa [score, I, laws] using H (f, 0, 0, 0)
  · simpa [score, I, laws] using H (0, f, 0, 0)
  · simpa [score, I, laws] using H (0, 0, f, 0)
  · simpa [score, I, laws] using H (0, 0, 0, f)

/- 二元边缘的弱收敛保证三元联合分布族的一致紧性，故四个推前分布的极限能同时实现。 -/
lemma realize {d : DataSet} (h : embed d ∈ closure (range (embed ∘ laws))) :
    ∃ μ, laws μ = d := by
  have := (comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp h)).mono
    (tendsto_laws tendsto_comap).le_comap
  obtain ⟨m, hm⟩ := exists_seq_tendsto (comap laws (𝓝 d))
  have h := tendsto_comap.comp hm
  have hK := h.isCompact_insert_range
  have K : IsCompact (closure (laws ⁻¹' insert d (range (laws ∘ m)))) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply ((isTightMeasureSet_of_isCompact_closure (hK.image continuous_fst).closure).map
        continuous_fst).subset
      rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨_, hν, rfl⟩, rfl⟩, Measure.map_map measurable_fst xy.continuous.measurable⟩
    · apply (isTightMeasureSet_of_isCompact_closure
        (hK.image continuous_snd.snd.fst).closure).subset
      rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hν, rfl⟩, rfl⟩
  exact ((K.image laws_continuous).isClosed.mem_of_tendsto h (.of_forall fun n =>
    mem_image_of_mem _ (subset_closure (mem_insert_of_mem _ (mem_range_self n))))).imp
      fun _ => And.right

/- 若四个分布不能同时实现，分离泛函给出一组测试函数。
在每个点质量上代入分离不等式，就得到了逐点上界。 -/
lemma tests_iff (P Q R : PairLaw) (ν : ProbabilityMeasure ℝ) :
    PassesTests P Q R ν ↔
      ∃ μ : Joint, HasPairs P Q R μ ∧ (μ : Measure Triple).map xyz = (ν : Measure ℝ) := by
  simp only [← laws_eq]
  refine ⟨fun ht => realize ?_, ?_⟩
  · by_contra h
    obtain ⟨L, c, hL, hc⟩ :=
      geometric_hahn_banach_closed_point embed_convex.closure isClosed_closure h
    obtain ⟨t, rfl⟩ := LinearMap.dualEmbedding_surjective pairing L
    refine (not_le_of_gt hc) ?_
    change I P t.1 + (I Q t.2.1 + (I R t.2.2.1 + I ν t.2.2.2)) ≤ c
    simp only [← add_assoc]
    refine ht _ _ _ _ c fun x y z => ?_
    have hh := hL _ (subset_closure (mem_range_self (diracProba (x, y, z))))
    change score (laws _) t < c at hh
    rw [score_laws] at hh
    exact (integral_dirac (payoff t) _ ▸ hh).le
  · rintro ⟨μ, hμ⟩ f g j k c hc
    have : score (laws μ) (f, g, j, k) ≤ c := by
      rw [score_laws]
      exact (integral_mono ((payoff _).integrable _) (integrable_const c)
        fun w => hc _ _ _).trans_eq (by simp)
    simpa [hμ, score, I, add_assoc] using this

end ProductLaw

theorem OMA.solution : type_of% @OMA.S_mo_408526_c2.main := by
  intro P Q R
  refine ⟨ProductLaw.tests_iff P Q R, ?_⟩
  suffices jointMeans P Q R = testMeans P Q R from this ▸ ⟨isGLB_sInf _, isLUB_sSup _⟩
  ext v
  simp only [jointMeans, testMeans, ProductLaw.tests_iff]
  constructor
  · rintro ⟨μ, hp, hi, rfl⟩
    exact ⟨μ.map ProductLaw.prod3.continuous.aemeasurable, ⟨μ, hp, rfl⟩,
      (integrable_map_measure (by fun_prop) ProductLaw.prod3.continuous.aemeasurable).mpr hi,
      congrArg _ (integral_map (f := id) ProductLaw.prod3.continuous.aemeasurable (by fun_prop)).symm⟩
  · rintro ⟨ν, ⟨μ, hp, hν⟩, hi, rfl⟩
    rw [← hν] at hi ⊢
    exact ⟨μ, hp, hi.comp_measurable ProductLaw.prod3.continuous.measurable,
      congrArg _ (integral_map (f := id) ProductLaw.prod3.continuous.aemeasurable (by fun_prop))⟩

end
