import OMAStatements.S_mo_260502_c2

open MeasureTheory Filter Set AddCircle OMA.S_mo_260502_c2
open scoped Topology

private theorem extractCutoffs (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hn : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f x)
    (N : ℕ → ℕ) (hN : StrictMono N) :
    ∃ M : ℕ → ℕ, StrictMono M ∧
      ∀ᵐ x : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
        Tendsto (fun j => ‖partialSum (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          (fun t => (f t : ℂ))) (N (M j)) (x : UnitAddCircle)‖) atTop (𝓝 (f x)) := by
  let g : ℝ → ℂ := fun t => f t
  have hg : MemLp g 2 (volume.restrict (Ioc 0 (0 + 1 : ℝ))) := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc]
    exact hf.ofReal
  have hl := hg.memLp_liftIoc.haarAddCircle
  let F := hl.toLp _
  let c := fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) g
  have hc : fourierCoeff F = c := by
    rw [fourierCoeff_congr_ae hl.coeFn_toLp]
    ext1 k
    simpa [c] using (fourierCoeff_liftIoc_eq (T := 1) (a := 0) g k)
  let L := ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle 1 _) ℂ
  have ht : Tendsto (fun j => L (partialSum c (N j))) atTop (𝓝 F) := by
    have hs := hasSum_fourier_series_L2 F
    rw [hc] at hs
    simp only [partialSum, map_sum, map_smul]
    exact hs.comp (Finset.tendsto_Icc_neg.comp hN.tendsto_atTop)
  obtain ⟨M, hM, hm⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨M, hM, ?_⟩
  have ha : ∀ᵐ z : UnitAddCircle, Tendsto (fun j => partialSum c (N (M j)) z)
      atTop (𝓝 (liftIoc 1 0 g z)) := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have he : ∀ᵐ z ∂(@haarAddCircle 1 _), ∀ n : ℕ,
        L (partialSum c n) z = partialSum c n z :=
      ae_all_iff.mpr fun n => ContinuousMap.coeFn_toLp _ _
    filter_upwards [hm, he, hl.coeFn_toLp] with z hz ez fz
    rw [← fz]
    exact hz.congr' (Eventually.of_forall fun j => ez _)
  have hp := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae ha
  rw [← restrict_Ioc_eq_restrict_Icc] at hn ⊢
  rw [zero_add] at hp
  filter_upwards [hp, hn, ae_restrict_mem measurableSet_Ioc] with x hx hfx hmem
  rw [liftIoc_coe_apply (by simpa using hmem : x ∈ Ioc 0 (0 + 1 : ℝ))] at hx
  simpa [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfx] using hx.norm

theorem OMA.solution : type_of% @OMA.S_mo_260502_c2.main := by
  intro f hf hn
  constructor
  · rintro ⟨p, q, hq, hb⟩
    obtain ⟨M, hM, hm⟩ := extractCutoffs f hf hn id strictMono_id
    refine ⟨p, q, hq, M, hM, ?_⟩
    filter_upwards [hb, hm] with x hx ht
    exact ⟨f x, hx, ht⟩
  · rintro ⟨p, q, hq, N, hN, hb⟩
    obtain ⟨M, hM, hm⟩ := extractCutoffs f hf hn N hN
    refine ⟨p, q, hq, ?_⟩
    filter_upwards [hb, hm] with x hx ht
    obtain ⟨y, hy, hlim⟩ := hx
    exact le_trans (le_of_eq (tendsto_nhds_unique ht (hlim.comp hM.tendsto_atTop))) hy
