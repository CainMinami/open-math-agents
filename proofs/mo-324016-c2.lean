import OMAStatements.S_mo_324016_c2

open MeasureTheory OMA.S_mo_324016_c2

namespace SphereBounds

private lemma measurable_direction (d : ℕ) : Measurable (direction d) := by
  have hx : Measurable (firstCoords d) :=
    (WithLp.measurable_toLp _ _).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)
  exact Measurable.subtype_mk
    (Measurable.ite (measurableSet_eq_fun hx measurable_const) measurable_const
      (hx.norm.inv.smul hx))

private lemma measurable_angle {d : ℕ} : Measurable (@angle d) := by
  unfold angle
  exact (Real.continuous_arccos.comp
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).measurable

private lemma measurable_distances {m n : ℕ} : Measurable (@distances m n) :=
  (measurable_angle.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_angle.comp (measurable_fst.snd.prodMk measurable_snd.snd))

private lemma measurable_cost (p : ℝ) : Measurable (cost p) := by
  unfold cost
  fun_prop

private lemma nonneg_cost {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ × ℝ) (p : ℝ) :
    0 ≤ (∫ x, cost p (f x) ∂μ) ^ p⁻¹ / 2 := by
  apply div_nonneg _ (by norm_num)
  exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma push_distances {m n : ℕ} {γ : Measure (S m × S n)}
    (h : Coupling (uniform m) (uniform n) γ) :
    Coupling (law m) (law n) ((γ.prod γ).map distances) := by
  have := h.1
  refine ⟨Measure.isProbabilityMeasure_map measurable_distances.aemeasurable, ?_, ?_⟩
  · unfold law
    rw [← h.2.1, Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_fst measurable_distances,
      Measure.map_map measurable_angle (measurable_fst.prodMap measurable_fst)]
    rfl
  · unfold law
    rw [← h.2.2, Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_snd measurable_distances,
      Measure.map_map measurable_angle (measurable_snd.prodMap measurable_snd)]
    rfl

private lemma shared (m n : ℕ) (p : ℝ) :
    ∃ γ, Coupling (uniform m) (uniform n) γ ∧
      equatorial p m n = (∫ w, cost p (distances w) ∂γ.prod γ) ^ p⁻¹ / 2 := by
  have : IsProbabilityMeasure gaussian := by unfold gaussian; infer_instance
  let f := fun z => (direction m z, direction n z)
  have hf : Measurable f := (measurable_direction m).prodMk (measurable_direction n)
  refine ⟨gaussian.map f, ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hf]; rfl
  · rw [Measure.map_map measurable_snd hf]; rfl
  · rw [Measure.map_prod_map _ _ hf hf, integral_map (f := fun w => cost p (distances w)) (hf.prodMap hf).aemeasurable
      ((measurable_cost p).comp measurable_distances).aestronglyMeasurable]
    rfl

end SphereBounds
open SphereBounds

theorem OMA.solution : type_of% @OMA.S_mo_324016_c2.main := by
  intro m n p hp
  have he := shared m n p
  have hu : gw p m n ≤ equatorial p m n := by
    unfold gw
    refine csInf_le ?_ ?_
    swap
    · exact he
    refine ⟨0, ?_⟩
    rintro _ ⟨γ, _, rfl⟩
    exact nonneg_cost _ _ _
  have hl : slb p m n ≤ gw p m n := by
    unfold gw
    apply le_csInf
    · exact ⟨_, he⟩
    rintro _ ⟨γ, hγ, rfl⟩
    unfold slb
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨ρ, _, rfl⟩
      exact nonneg_cost ρ id p
    · refine ⟨_, push_distances hγ, ?_⟩
      rw [integral_map measurable_distances.aemeasurable (measurable_cost p).aestronglyMeasurable]
  refine ⟨hl, hu, ?_⟩
  rintro rfl
  have hz : equatorial p m m = 0 := by
    have h : p ≠ 0 := by linarith
    simp [equatorial, Real.zero_rpow h, Real.zero_rpow (inv_ne_zero h)]
  have hn : 0 ≤ slb p m m := by
    obtain ⟨γ, hγ, _⟩ := he
    unfold slb
    apply le_csInf
    · exact ⟨_, _, push_distances hγ, rfl⟩
    · rintro _ ⟨ρ, _, rfl⟩
      exact nonneg_cost ρ id p
  exact ⟨le_antisymm (hl.trans (hu.trans_eq hz)) hn,
    le_antisymm (hu.trans_eq hz) (hn.trans hl), hz⟩
