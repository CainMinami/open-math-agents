import OMAStatements.S_mo_145398_c2

open MeasureTheory Filter OMA.S_mo_145398_c2
open scoped ENNReal

namespace Agreement

variable {Ω : Type} [MeasurableSpace Ω]

private theorem zero_iff (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set Ω) : μ.real A - ν.real A = 0 ↔ μ A = ν A := by
  rw [sub_eq_zero]
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ν A)

private theorem closed_test (D : MeasurableSpace.DynkinSystem Ω) (g : Set Ω → ℝ)
    (e : Series Ω → Finset ℕ → ℝ) (t : Test Ω) :
    IsClosed {x | passes D g e x t} := by
  rcases t with A | ⟨f,s⟩
  · by_cases h : MeasurableSet A
    · by_cases d : D.Has A
      · simp only [passes, d, true_or, true_implies, not_true_eq_false, false_implies,
          implies_true, and_true]
        exact isClosed_eq (continuous_apply A) continuous_const
      · simp only [passes, d, h, not_true_eq_false, or_self, false_implies, true_implies,
          not_false_eq_true, true_and]
        exact isClosed_le continuous_const (continuous_apply A).abs
    · simp only [passes, h, not_false_eq_true, or_true, true_implies, false_implies, and_true]
      exact isClosed_eq (continuous_apply A) continuous_const
  · simp only [passes]
    apply isClosed_le _ continuous_const
    exact (continuous_finsetSum s (fun i _ => continuous_apply (f.val i))).dist
      (continuous_apply (⋃ i, f.val i))

-- Adding a common atom keeps normalization valid even for the zero signed measure.
private theorem realize (a : Ω) (v : SignedMeasure Ω) (hv : v Set.univ = 0) :
    ∃ μ ν : Measure Ω, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ∀ A, MeasurableSet A → (v A = 0 ↔ μ A = ν A) := by
  let p := v.toJordanDecomposition.posPart
  let q := v.toJordanDecomposition.negPart
  have eq (A : Set Ω) (h : MeasurableSet A) : v A = 0 ↔ p A = q A := by
    rw [v.apply_eq_posPart_real_sub_negPart_real h]
    exact zero_iff p q A
  have hu := (eq _ MeasurableSet.univ).mp hv
  let d := Measure.dirac a
  let c := (p + d) Set.univ
  have hc : c ≠ 0 := by simp [c, d, Measure.add_apply]
  have ht : c ≠ ⊤ := measure_ne_top _ _
  have hq : (q + d) Set.univ = c := by
    unfold c
    rw [Measure.add_apply, Measure.add_apply, hu]
  refine ⟨c⁻¹ • (p + d), c⁻¹ • (q + d), ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact ENNReal.inv_mul_cancel hc ht
  · rw [Measure.smul_apply, smul_eq_mul, hq]
    exact ENNReal.inv_mul_cancel hc ht
  · intro A h
    rw [eq A h, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr hc),
      Measure.add_apply, Measure.add_apply, ENNReal.add_left_inj (measure_ne_top d A)]

end Agreement

open Agreement

theorem OMA.solution : type_of% @OMA.S_mo_145398_c2.main := by
  intro Ω m D hD
  constructor
  · rintro ⟨μ, ν, hμ, hν, h⟩
    let v := μ.toSignedMeasure - ν.toSignedMeasure
    have eq (A : Set Ω) (ha : MeasurableSet A) : v A = 0 ↔ μ A = ν A := by
      unfold v
      rw [Measure.toSignedMeasure_sub_apply ha, zero_iff]
    refine ⟨nonempty_of_isProbabilityMeasure μ, fun A => |v A|,
      fun f s => dist (∑ i ∈ s, v (f.val i)) (v (⋃ i, f.val i)), ?_, ?_, ?_⟩
    · intro A ha hn
      exact abs_pos.mpr fun hz => hn ((h A).mpr ⟨ha, (eq A ha).mp hz⟩)
    · intro f
      apply tendsto_iff_dist_tendsto_zero.mp
      exact v.m_iUnion f.property.1 f.property.2
    · intro L
      have bound (A : Set Ω) : -1 ≤ v A ∧ v A ≤ 1 := by
        by_cases ha : MeasurableSet A
        · unfold v
          rw [Measure.toSignedMeasure_sub_apply ha]
          constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),
            measureReal_nonneg (μ := ν) (s := A), measureReal_le_one (μ := μ) (s := A),
            measureReal_le_one (μ := ν) (s := A)]
        · rw [v.not_measurable ha]
          norm_num
      refine ⟨fun A => v A, ⟨fun A => (bound A).1, fun A => (bound A).2⟩, ?_⟩
      rintro (A | ⟨f,s⟩) _
      · refine ⟨?_, fun _ _ => le_rfl⟩
        rintro (hd | hn)
        · exact (eq A (hD A hd)).mpr ((h A).mp hd).2
        · exact v.not_measurable hn
      · exact le_rfl
  · rintro ⟨⟨a⟩, g, e, hg, he, hL⟩
    have K : IsCompact (Set.Icc (fun _ : Set Ω => (-1 : ℝ)) (fun _ => 1)) := isCompact_Icc
    obtain ⟨x, _, hx⟩ := K.inter_iInter_nonempty _ (closed_test D g e) (by
      intro L
      obtain ⟨y, hy, h⟩ := hL L
      exact ⟨y, hy, Set.mem_iInter₂.mpr h⟩)
    rw [Set.mem_iInter] at hx
    have H : ∀ t, passes D g e x t := hx
    have hz (A : Set Ω) (h : D.Has A ∨ ¬ MeasurableSet A) : x A = 0 :=
      (H (.inl A)).1 h
    let v : SignedMeasure Ω := {
      measureOf' := x
      empty' := hz _ (.inl D.has_empty)
      not_measurable' := fun A hn => hz A (.inr hn)
      m_iUnion' := by
        intro f hf hd
        let F : Series Ω := ⟨f, hf, hd⟩
        change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, x (f i)) atTop (nhds (x (⋃ i, f i)))
        apply tendsto_iff_dist_tendsto_zero.mpr
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he F)
          (fun _ => dist_nonneg) (fun s => H (.inr (F,s))) }
    obtain ⟨μ, ν, hμ, hν, eq⟩ := realize a v (hz _ (.inl D.has_univ))
    refine ⟨μ, ν, hμ, hν, fun A => ⟨fun hd =>
      ⟨hD A hd, (eq A (hD A hd)).mp (hz _ (.inl hd))⟩, ?_⟩⟩
    rintro ⟨ha, heq⟩
    by_contra hn
    have hpos := lt_of_lt_of_le (hg A ha hn) ((H (.inl A)).2 ha hn)
    exact (abs_pos.mp hpos) ((eq A ha).mpr heq)
