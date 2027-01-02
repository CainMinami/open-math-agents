import OMAStatements.S_mo_83482_c2

open MeasureTheory Set Filter Topology OMA.S_mo_83482_c2

theorem OMA.solution : type_of% @OMA.S_mo_83482_c2.main := by
  intro Ω m μ hμ
  constructor
  · intro X Y Z W _ _ hZ hW
    have h : ∀ᵐ ω ∂μ, ∀ q : ℚ, Z q ω = W q ω :=
      ae_all_iff.2 fun q => (hZ.2.1 q).trans (hW.2.1 q).symm
    filter_upwards [h, hZ.2.2, hW.2.2] with ω he hz hw
    intro t
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    have hl : Tendsto (fun n => (u n : ℝ)) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hu n).le⟩
    exact tendsto_nhds_unique ((hz t).tendsto.comp hl)
      (((hw t).tendsto.comp hl).congr (fun n => (he (u n)).symm))
  · intro F hF hp hlt B X Y
    have hb : Integrable B μ := (integrable_const (1 : ℝ)).indicator hF
    have hy (t : ℝ) : Measurable (Y t) :=
      measurable_const.mul (measurable_const.indicator hF)
    refine ⟨fun t => ⟨?_, hy t⟩, fun ω => continuous_id.mul continuous_const, ?_⟩
    · unfold X
      split
      · exact hb
      · exact integrable_zero _ _ _
    rintro ⟨Z, _, hz, hc⟩
    have h0 : Z 0 =ᵐ[μ] fun _ => μ.real F := by
      have e := hz 0
      have ey : Y 0 = fun _ => 0 := by funext ω; simp [Y]
      rw [ey, MeasurableSpace.comap_const, condExp_bot] at e
      have hi : ∫ ω, B ω ∂μ = μ.real F := integral_indicator_one hF
      simpa [X, hi] using e
    have hpos (t : ℝ) (ht : 0 < t) (ht' : t < 1) : Z t =ᵐ[μ] B := by
      have he : B = (fun x : ℝ => x / t) ∘ Y t := by
        funext ω
        simp [Y, mul_div_cancel_left₀ _ ht.ne']
      have hm : Measurable[MeasurableSpace.comap (Y t) Real.measurableSpace] B :=
        Measurable.of_comap_le (MeasurableSpace.comap_le_comap_of_eq_comp
          _ (measurable_id.div_const t) he)
      have e := hz t
      rw [show X t = B from if_pos ⟨ht.le, ht'⟩,
        condExp_of_stronglyMeasurable (hy t).comap_le hm.stronglyMeasurable hb] at e
      exact e
    obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
    have he : ∀ᵐ ω ∂μ, ∀ n, Z (u n) ω = B ω :=
      ae_all_iff.2 fun n => hpos _ (hu n).1 (hu n).2
    obtain ⟨ω, hw, hw0, hwc⟩ := (he.and (h0.and hc)).exists
    have hl : Tendsto u atTop (𝓝[Ici (0 : ℝ)] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => (hu n).1.le⟩
    have eq : Z 0 ω = B ω := tendsto_nhds_unique ((hwc 0).tendsto.comp hl)
      (tendsto_const_nhds.congr (fun n => (hw n).symm))
    rw [hw0] at eq
    by_cases hf : ω ∈ F
    · exact hlt.ne (by simpa [B, hf] using eq)
    · exact hp.ne' (by simpa [B, hf] using eq)
