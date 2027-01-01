import OMAStatements.S_mo_315624_c2

open MeasureTheory

namespace LebesgueCoordinates

noncomputable section

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

private def singularSpace : Submodule ℝ (SignedMeasure X) where
  carrier := {s | s ⟂ᵥ μ.toENNRealVectorMeasure}
  zero_mem' := VectorMeasure.MutuallySingular.zero_left
  add_mem' := fun ha hb => VectorMeasure.MutuallySingular.add_left ha hb
  smul_mem' := fun r _ ha => VectorMeasure.MutuallySingular.smul_left r ha

private def coordinates :
    SignedMeasure X ≃ₗ[ℝ] singularSpace μ × (X →₁[μ] ℝ) where
  toFun v := (⟨v.singularPart μ, v.mutuallySingular_singularPart μ⟩,
    (v.integrable_rnDeriv μ).toL1 (v.rnDeriv μ))
  invFun z := z.1.val + μ.withDensityᵥ z.2
  left_inv v := by
    dsimp only
    rw [WithDensityᵥEq.congr_ae (v.integrable_rnDeriv μ).coeFn_toL1]
    exact v.singularPart_add_withDensity_rnDeriv_eq μ
  right_inv := by
    rintro ⟨s, g⟩
    apply Prod.ext
    · apply Subtype.ext
      exact (SignedMeasure.eq_singularPart (μ := μ) s.val g s.property rfl).symm
    · apply Lp.ext
      exact ((SignedMeasure.integrable_rnDeriv (s.val + μ.withDensityᵥ g) μ).coeFn_toL1).trans
        (SignedMeasure.eq_rnDeriv (μ := μ) s.val g (L1.integrable_coeFn g) s.property rfl).symm
  map_add' v w := by
    apply Prod.ext
    · exact Subtype.ext (v.singularPart_add w μ)
    · change ((v + w).integrable_rnDeriv μ).toL1 _ =
        (v.integrable_rnDeriv μ).toL1 _ + (w.integrable_rnDeriv μ).toL1 _
      rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff]
      exact v.rnDeriv_add w μ
  map_smul' r v := by
    apply Prod.ext
    · exact Subtype.ext (v.singularPart_smul μ r)
    · change ((r • v).integrable_rnDeriv μ).toL1 _ = r • (v.integrable_rnDeriv μ).toL1 _
      rw [← Integrable.toL1_smul', Integrable.toL1_eq_toL1_iff]
      exact v.rnDeriv_smul μ r

private theorem ac_axis (v : SignedMeasure X) :
    v ≪ᵥ μ.toENNRealVectorMeasure ↔ (coordinates μ v).1 = 0 := by
  rw [SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq]
  have h := v.singularPart_add_withDensity_rnDeriv_eq μ
  constructor
  · intro hv
    apply Subtype.ext
    change v.singularPart μ = 0
    rw [hv] at h
    exact add_right_cancel (h.trans (zero_add v).symm)
  · intro hv
    have hz : v.singularPart μ = 0 := congrArg Subtype.val hv
    rwa [hz, zero_add] at h

omit [SigmaFinite μ] in
private theorem orthogonal (s : singularSpace μ) (g : X →₁[μ] ℝ) :
    s.val.totalVariation ⟂ₘ SignedMeasure.totalVariation (μ.withDensityᵥ g) := by
  apply (SignedMeasure.mutuallySingular_iff _ _).mp
  obtain ⟨E, hE, hs, hμ⟩ := (show s.val ⟂ᵥ μ.toENNRealVectorMeasure from s.property)
  exact ⟨E, hE, hs, fun A hA => μ.withDensityᵥ_absolutelyContinuous g (hμ A hA)⟩

variable (p n : Measure X) [SigmaFinite p] [SigmaFinite n]

private def density (x : X) : ℝ :=
  (p.rnDeriv μ x).toReal - (n.rnDeriv μ x).toReal

private theorem positive_density (h : p ⟂ₘ n) :
    μ.withDensity (fun x => ENNReal.ofReal (density μ p n x)) =
      μ.withDensity (p.rnDeriv μ) := by
  have hp := p.rnDeriv_restrict μ h.measurableSet_nullSet
  have hn := n.rnDeriv_restrict μ h.measurableSet_nullSet.compl
  rw [h.restrict_nullSet] at hp
  rw [h.restrict_compl_nullSet] at hn
  apply withDensity_congr_ae
  filter_upwards [hp.symm.trans (Measure.rnDeriv_zero μ),
    hn.symm.trans (Measure.rnDeriv_zero μ), p.rnDeriv_ne_top μ] with x hpx hnx hfin
  by_cases hx : x ∈ h.nullSet
  · simp only [Set.indicator_of_mem hx, Pi.zero_apply] at hpx
    simp [density, hpx, ENNReal.ofReal_eq_zero]
  · simp only [Set.indicator_of_mem (show x ∈ h.nullSetᶜ from hx), Pi.zero_apply] at hnx
    simp [density, hnx, ENNReal.ofReal_toReal hfin]

private theorem exhaustion :
    ∃ U : ℕ → Set X, Monotone U ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i, MeasurableSet (U i) ∧ IsFiniteMeasure (μ.restrict (U i)) ∧
        IsFiniteMeasure (p.restrict (U i)) ∧ IsFiniteMeasure (n.restrict (U i)) := by
  let m := μ + (p + n)
  refine ⟨spanningSets m, monotone_spanningSets m, iUnion_spanningSets m, fun i => ?_⟩
  have h := measure_spanningSets_lt_top m i
  simp only [m, Measure.add_apply, ENNReal.add_lt_top] at h
  exact ⟨measurableSet_spanningSets m i, isFiniteMeasure_restrict.mpr h.1.ne,
    isFiniteMeasure_restrict.mpr h.2.1.ne, isFiniteMeasure_restrict.mpr h.2.2.ne⟩

private theorem local_coordinates (h : p ⟂ₘ n) (E : Set X) (hE : MeasurableSet E)
    [IsFiniteMeasure (p.restrict E)] [IsFiniteMeasure (n.restrict E)] :
    let v := (p.restrict E).toSignedMeasure - (n.restrict E).toSignedMeasure
    (coordinates μ v).1.val.toJordanDecomposition.posPart = (p.singularPart μ).restrict E ∧
    (coordinates μ v).1.val.toJordanDecomposition.negPart = (n.singularPart μ).restrict E ∧
    ⇑(coordinates μ v).2 =ᵐ[μ] E.indicator (density μ p n) := by
  intro v
  have hd : p.restrict E ⟂ₘ n.restrict E :=
    h.mono Measure.restrict_le_self Measure.restrict_le_self
  let j : JordanDecomposition X := ⟨p.restrict E, n.restrict E, hd⟩
  have hj : v.toJordanDecomposition = j := j.toJordanDecomposition_toSignedMeasure
  let k : JordanDecomposition X :=
    ⟨(p.restrict E).singularPart μ, (n.restrict E).singularPart μ,
      hd.mono (Measure.singularPart_le _ _) (Measure.singularPart_le _ _)⟩
  have hk : (coordinates μ v).1.val.toJordanDecomposition = k := by
    apply SignedMeasure.toJordanDecomposition_eq
    change v.singularPart μ = k.toSignedMeasure
    exact congrArg (fun z : JordanDecomposition X =>
      (z.posPart.singularPart μ).toSignedMeasure - (z.negPart.singularPart μ).toSignedMeasure) hj
  rw [hk]
  refine ⟨p.singularPart_restrict μ hE, n.singularPart_restrict μ hE, ?_⟩
  refine (v.integrable_rnDeriv μ).coeFn_toL1.trans ?_
  rw [SignedMeasure.rnDeriv_def, hj]
  filter_upwards [p.rnDeriv_restrict μ hE, n.rnDeriv_restrict μ hE] with x hp hn
  by_cases hx : x ∈ E <;> simp [j, hp, hn, Set.indicator, hx, density]

end

end LebesgueCoordinates

open LebesgueCoordinates

theorem OMA.solution : type_of% @OMA.S_mo_315624_c2.main := by
  intro X m μ hμ
  refine ⟨singularSpace μ, coordinates μ, fun _ => Iff.rfl, fun _ _ => rfl,
    ac_axis μ, orthogonal μ, ?_⟩
  intro p n hp hn h hf
  have hpos := positive_density μ p n h
  have hneg : μ.withDensity (fun x => ENNReal.ofReal (-density μ p n x)) =
      μ.withDensity (n.rnDeriv μ) := by
    simpa only [density, neg_sub] using positive_density μ n p h.symm
  refine ⟨p.singularPart μ, n.singularPart μ, density μ p n, ?_,
    h.mono (p.singularPart_le μ) (n.singularPart_le μ),
    (p.mutuallySingular_singularPart μ).add_left (n.mutuallySingular_singularPart μ),
    ?_, ?_, ?_, exhaustion μ p n, local_coordinates μ p n h⟩
  · exact (p.measurable_rnDeriv μ).ennreal_toReal.sub (n.measurable_rnDeriv μ).ennreal_toReal
  · rw [hpos]
    exact p.haveLebesgueDecomposition_add μ
  · rw [hneg]
    exact n.haveLebesgueDecomposition_add μ
  · rw [hpos, hneg]
    rcases hf with hfp | hfn
    · exact Or.inl ⟨inferInstance, inferInstance⟩
    · exact Or.inr ⟨inferInstance, inferInstance⟩
