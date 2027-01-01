import OMAStatements.S_mo_437117_c2

open OMA.S_mo_437117_c2 Filter Topology OnePoint

private theorem forceIVT (U : Type) [TopologicalSpace U] : ForcesIVT U := by
  intro f hf
  have roots : ∀ u : U, ∃ t : unitInterval, f (u, t) = 0 := by
    intro u
    have hc : Continuous (fun t : unitInterval => f (u, t)) :=
      f.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from
      zero_le_one) hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (f (u, 0)) (f (u, 1)) from hf u)
    exact ⟨t, ht⟩
  refine ⟨roots, ?_⟩
  intro p a ha
  choose r hr using roots
  let x : ℕ → unitInterval := fun n => r (p ↑(a n))
  obtain ⟨l, _, b, hb, hl⟩ := isCompact_univ.tendsto_subseq
    (fun n => Set.mem_univ (x n))
  let t : SeqStage → unitInterval := fun z => Option.elim z l (x ∘ b)
  have ht : Continuous t := (OnePoint.continuous_iff_from_nat t).2 hl
  refine ⟨b, hb, ⟨t, ht⟩, ?_, fun n => hr (p ↑(a (b n)))⟩
  have hp : Tendsto (fun n : ℕ => p ↑(a (b n))) atTop (𝓝 (p ∞)) :=
    ((OnePoint.continuous_iff_from_nat p).1 p.continuous).comp
      (ha.tendsto_atTop.comp hb.tendsto_atTop)
  have h := (f.continuous.tendsto (p ∞, l)).comp (hp.prodMk_nhds hl)
  exact tendsto_nhds_unique h ((tendsto_const_nhds (x := (0 : ℝ))).congr
    (fun n => (hr (p ↑(a (b n)))).symm))

theorem OMA.solution : type_of% @OMA.S_mo_437117_c2.main :=
  ⟨forceIVT Unit, forceIVT SeqStage⟩
