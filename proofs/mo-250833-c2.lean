import OMAStatements.S_mo_250833_c2

open MeasureTheory Filter Set OMA.S_mo_250833_c2
open scoped Topology

variable {Ω : Type} [m : MeasurableSpace Ω] {T : ℝ}

private theorem criterion {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration (Time T) m} {Z : Time T → Ω → ℝ} (ha : StronglyAdapted F Z) :
    Martingale Z F μ ↔ (∀ t, Integrable (Z t) μ) ∧ Tests μ F Z := by
  constructor
  · intro h
    exact ⟨h.integrable, fun _ _ hst _ hA => h.setIntegral_eq hst hA⟩
  · rintro ⟨hi, ht⟩
    refine ⟨ha, fun s t hst => ?_⟩
    exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
      (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ht s t hst A hA)
      (ha s).aestronglyMeasurable).symm

theorem OMA.solution : type_of% @OMA.S_mo_250833_c2.main := by
  intro Ω m T hT P μ hμ Y hY law rep M adapt H Z G
  have prob (i) : IsProbabilityMeasure (P i) := by
    rw [← law i]
    exact Measure.isProbabilityMeasure_map (hY i).aemeasurable
  have meas (i t) : StronglyMeasurable (M i t) :=
    (adapt i t).mono ((past T).le t)
  have ad (i) : StronglyAdapted (H i) (Z i) := by
    intro t
    have hy : Measurable[H i t, past T t] (Y i) :=
      fun _ hB => ⟨_, hB, rfl⟩
    exact (adapt i t).comp_measurable hy
  have transfer (i) : Martingale (M i) (past T) (P i) ↔ Martingale (Z i) (H i) μ := by
    rw [criterion (adapt i), criterion (ad i)]
    refine and_congr (forall_congr' fun t => ?_) ?_
    · rw [← law i]
      exact integrable_map_measure (meas i t).aestronglyMeasurable (hY i).aemeasurable
    have eq (A : Set (D T)) (hA : MeasurableSet A) (t) :
        (∫ x in A, M i t x ∂P i) = ∫ ω in (Y i) ⁻¹' A, Z i t ω ∂μ := by
      rw [← law i]
      exact setIntegral_map hA (meas i t).aestronglyMeasurable (hY i).aemeasurable
    constructor
    · intro h s t hst A hA
      obtain ⟨B, hB, rfl⟩ := hA
      have hb := (past T).le s B hB
      rw [← eq B hb, ← eq B hb]
      exact h s t hst B hB
    · intro h s t hst A hA
      have ha := (past T).le s A hA
      rw [eq A ha, eq A ha]
      exact h s t hst _ ⟨A, hA, rfl⟩
  refine ⟨?_, transfer, ?_, ?_⟩
  · rintro f hf ⟨C, hC⟩ hc
    have eq (i) : (∫ x, f x ∂P i) = ∫ ω, f (Y i ω) ∂μ := by
      rw [← law i]
      exact integral_map (hY i).aemeasurable hf.aestronglyMeasurable
    simp only [eq]
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf.comp (hY (some n))).aestronglyMeasurable) (integrable_const C)
      (fun _ => Eventually.of_forall fun _ => hC _) (rep.mono fun _ h => hc _ _ h)
  · intro hm
    have allF (F : Filtration (Time T) m) (hle : G ≤ F) :
        (∀ i, Martingale (Z i) F μ) ↔ ∀ i, Tests μ F (Z i) := by
      refine forall_congr' fun i => ?_
      have hi : H i ≤ F := (le_iSup H i).trans hle
      have ha : StronglyAdapted F (Z i) := fun t => (ad i t).mono (hi t)
      rw [criterion ha, and_iff_right ((transfer i).mp (hm i)).integrable]
    refine ⟨allF, ?_, fun ht => ⟨G, le_rfl, (allF G le_rfl).mpr ht⟩⟩
    rintro ⟨F, hle, hf⟩ i s t hst A hA
    exact (hf i).setIntegral_eq hst (hle s A hA)
  · intro hc hb F hle
    have ha : StronglyAdapted F (Z none) := fun t => (ad none t).mono (hle t)
    have conv (t) : ∀ᵐ ω ∂μ,
        Tendsto (fun n => Z (some n) t ω) atTop (𝓝 (Z none t ω)) := by
      have h := hc t
      rw [← law none] at h
      filter_upwards [rep, ae_of_ae_map (hY none).aemeasurable h] with ω hx hy
      exact hy _ hx
    have hi (t) : Integrable (Z none t) μ := by
      obtain ⟨b, bi, bd⟩ := hb t
      exact ⟨((ha t).mono (F.le t)).aestronglyMeasurable,
        hasFiniteIntegral_of_dominated_convergence bi.hasFiniteIntegral bd (conv t)⟩
    have lim (t) (A : Set Ω) :
        Tendsto (fun n => ∫ ω in A, Z (some n) t ω ∂μ) atTop
          (𝓝 (∫ ω in A, Z none t ω ∂μ)) := by
      obtain ⟨b, bi, bd⟩ := hb t
      exact tendsto_integral_of_dominated_convergence b
        (fun n => ((meas (some n) t).comp_measurable (hY (some n))).aestronglyMeasurable)
        bi.integrableOn (fun n => ae_restrict_of_ae (bd n)) (ae_restrict_of_ae (conv t))
    rw [criterion ha, and_iff_right hi]
    constructor
    · intro h s t hst A hA
      have l := (lim t A).sub (lim s A)
      rw [h s t hst A hA, sub_self] at l
      exact l
    · intro h s t hst A hA
      exact (sub_eq_zero.mp (tendsto_nhds_unique ((lim t A).sub (lim s A))
        (h s t hst A hA))).symm
