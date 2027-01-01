import OMAStatements.S_mo_420675_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_420675_c2.main := by
  intro R S _ _ t q hq
  let : TopologicalSpace R := t.toTopologicalSpace
  let u := RingTopology.coinduced q
  have finest (v : RingTopology S) (h : @Continuous R S t.toTopologicalSpace v.toTopologicalSpace q) :
      u ≤ v := sInf_le (show TopologicalSpace.coinduced q t.toTopologicalSpace ≤
        v.toTopologicalSpace from continuous_iff_coinduced_le.mp h)
  refine ⟨u, RingTopology.coinduced_continuous q, finest, ?_⟩
  intro T _ w f hf fac
  obtain ⟨g, rfl⟩ := fac
  refine ⟨g, ⟨rfl, ?_⟩, ?_⟩
  · let : TopologicalSpace T := w.toTopologicalSpace
    let : IsTopologicalRing T := w.toIsTopologicalRing
    let : TopologicalSpace S := TopologicalSpace.induced g w.toTopologicalSpace
    let : IsTopologicalAddGroup S := topologicalAddGroup_induced g
    let : ContinuousMul S := continuousMul_induced g
    let v : RingTopology S := { toTopologicalSpace := ‹TopologicalSpace S›
                                continuous_add := continuous_add
                                continuous_neg := continuous_neg
                                continuous_mul := continuous_mul }
    apply continuous_iff_le_induced.mpr
    exact finest v (continuous_induced_rng.mpr hf)
  · intro k hk
    have e : RingCat.ofHom k = RingCat.ofHom g := by
      apply (cancel_epi (RingCat.ofHom q)).mp
      rw [← RingCat.ofHom_comp, ← RingCat.ofHom_comp, hk.1]
    exact congrArg (fun a => a.hom) e
