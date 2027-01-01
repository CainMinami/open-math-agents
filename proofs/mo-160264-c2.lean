import OMAStatements.S_mo_160264_c2

open MeasureTheory Set OMA.S_mo_160264_c2

/- If one point is always present and another is present with probability
p strictly between zero and one, use the latter event as the payoff.
The two forced values alone contribute at least p + p(1-p). -/
private theorem obstruction {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Set E)
    (a b : E) (ha : ∀ ω, a ∈ X ω) (A : Set Ω) (hb : {ω | b ∈ X ω} = A)
    (hm : MeasurableSet A) (hp : 0 < μ.real A) (hq : μ.real A < 1) :
    ¬ ∃ g, IsMembershipExpectation μ X (A.indicator (fun _ => (1 : ℝ))) g := by
  rintro ⟨g, h, _, hi, _, he⟩
  have ha' : {ω | a ∈ X ω} = univ := Set.eq_univ_of_forall ha
  have ga := h a
  rw [ha', probReal_univ, mul_one, setIntegral_univ, integral_indicator hm,
    setIntegral_const, smul_eq_mul, mul_one] at ga
  have ga' := ga zero_lt_one
  have gb := h b
  rw [hb, setIntegral_indicator hm, inter_self, setIntegral_const,
    smul_eq_mul, mul_one] at gb
  have gb' : g b = 1 := mul_right_cancel₀ hp.ne' ((gb hp).trans (one_mul _).symm)
  let p := μ.real A
  let f := tailHit μ X g
  have full (t : ℝ) (ht : t < p) : f t = 1 := by
    have hu : hits X {x | t < g x} = univ :=
      Set.eq_univ_of_forall fun ω => ⟨a, ha ω, show t < g a by rwa [ga']⟩
    change μ.real _ = 1
    rw [hu, probReal_univ]
  have lower (t : ℝ) (ht : t < 1) : p ≤ f t := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    exact ⟨b, (show ω ∈ {ω | b ∈ X ω} by rwa [hb]), show t < g b by rwa [gb']⟩
  have neg : (∫ t in Iic (0 : ℝ), f t - 1) = 0 := by
    calc
      _ = ∫ _t in Iic (0 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact sub_eq_zero.mpr (full t (lt_of_le_of_lt ht hp))
      _ = 0 := integral_zero _ _
  rw [neg, add_zero, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at he
  have hs : Ioo 0 p ∪ Ioo p 1 ⊆ Ioi (0 : ℝ) := by
    rintro t (ht | ht)
    · exact ht.1
    · exact hp.trans ht.1
  have h₁ : IntegrableOn f (Ioo 0 p) := hi.mono_set (subset_union_left.trans hs)
  have h₂ : IntegrableOn f (Ioo p 1) := hi.mono_set (subset_union_right.trans hs)
  have d : Disjoint (Ioo 0 p) (Ioo p 1) :=
    Set.disjoint_left.mpr fun _ h₁' h₂' => h₁'.2.not_ge h₂'.1.le
  have bound : (∫ t in Ioo 0 p ∪ Ioo p 1, f t) ≤ p := by
    refine le_trans ?_ he.le
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      (Filter.Eventually.of_forall hs)
  rw [setIntegral_union d measurableSet_Ioo h₁ h₂] at bound
  have left : (∫ _t in Ioo 0 p, (1 : ℝ)) ≤ ∫ t in Ioo 0 p, f t :=
    setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) h₁ measurableSet_Ioo
      fun t ht => (full t ht.2).ge
  have right : (∫ _t in Ioo p 1, p) ≤ ∫ t in Ioo p 1, f t :=
    setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) h₂ measurableSet_Ioo
      fun t ht => lower t ht.2
  rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hp.le,
    smul_eq_mul, mul_one] at left
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hq.le),
    smul_eq_mul] at right
  exact (lt_add_of_pos_right p (mul_pos (sub_pos.mpr hq) hp)).not_ge
    ((add_le_add left right).trans bound)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160264_c2.main) := by
  intro H
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let X : ℝ → Set ℝ := fun ω => Icc 0 (max 0 ω)
  have hX : RandomClosed X := by
    refine ⟨fun _ => isClosed_Icc, fun U _ => ?_⟩
    have hu : IsUpperSet (hits X U) := by
      intro x y hxy hx
      obtain ⟨z, hz, hzU⟩ := hx
      exact ⟨z, ⟨hz.1, hz.2.trans (max_le_max le_rfl hxy)⟩, hzU⟩
    classical
    let F : ℝ → ℝ := fun x => if x ∈ hits X U then 1 else 0
    have hF : Monotone F := by
      intro x y hxy
      by_cases hx : x ∈ hits X U
      · simp [F, hx, hu hxy hx]
      · by_cases hy : y ∈ hits X U <;> simp [F, hx, hy]
    have eq : hits X U = F ⁻¹' {1} := by
      ext x
      simp [F]
    rw [eq]
    exact hF.measurable (measurableSet_singleton _)
  let A : Set ℝ := Ici (1/2)
  have hm : MeasurableSet A := measurableSet_Ici
  have hb : {ω | (1/2 : ℝ) ∈ X ω} = A := by
    ext ω
    simp [X, A] <;> norm_num
  have hp : μ.real A = 1/2 := by
    have hi : A ∩ Icc 0 1 = Icc (1/2 : ℝ) 1 := by
      ext ω
      simp [A]
      intro h _
      linarith
    rw [Measure.real, Measure.restrict_apply hm, hi, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact obstruction μ X 0 (1/2) (fun _ => ⟨le_rfl, le_max_left _ _⟩) A hb hm
    (by rw [hp]; norm_num) (by rw [hp]; norm_num)
    (H μ X _ hX ((integrable_const (1 : ℝ)).indicator hm))
