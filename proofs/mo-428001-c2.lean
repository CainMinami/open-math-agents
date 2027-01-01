import OMAStatements.S_mo_428001_c2

namespace OMA.S_mo_428001_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

private theorem char_pos [IsOrderedAddMonoid E] {f : StrongDual ℝ E} (hf : character f) : positive f := by
  intro x hx
  have he := hf x
  rw [abs_of_nonneg hx] at he
  exact he.symm ▸ abs_nonneg (f x)

private theorem extend_upper (ha : positiveApprox E) (x z : Bidual E)
    (h : ∀ f : StrongDual ℝ E, character f → |x f| ≤ z f) : upper x z := by
  intro f hf
  have hc : IsClosed {g : StrongDual ℝ E | |x g| ≤ z g} :=
    isClosed_le x.toStrongDual.continuous.abs z.toStrongDual.continuous
  refine closure_minimal ?_ hc (ha f hf)
  rintro _ ⟨n, u, hu, rfl⟩
  change |x.toStrongDual (∑ i, u i)| ≤ z.toStrongDual (∑ i, u i)
  rw [map_sum, map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h _ (hu i))

omit [Lattice E] in
private theorem compact_image (A : Set E) (hb : Bornology.IsBounded A) :
    IsCompact (closure (J '' A)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) R).of_isClosed_subset
    isClosed_closure
  refine closure_minimal ?_ (WeakDual.isClosed_closedBall _ _)
  rintro _ ⟨x, hx, rfl⟩
  change NormedSpace.inclusionInDoubleDual ℝ E x ∈ Metric.closedBall 0 R
  exact Metric.mem_closedBall.mpr ((dist_zero_right (NormedSpace.inclusionInDoubleDual ℝ E x)).trans_le
    ((NormedSpace.double_dual_bound ℝ E x).trans (hR x hx)))

end OMA.S_mo_428001_c2

open OMA.S_mo_428001_c2

theorem OMA.solution : type_of% @OMA.S_mo_428001_c2.main := by
  intro E _ _ _ _ _ _ _ ha A hb
  let K := closure (J '' A)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_image A hb)
  let S : Set (Bidual E × K) :=
    {p | ∀ f : StrongDual ℝ E, character f → |p.1 f| ≤ |p.2.val f|}
  have hs : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ => ?_
    have he : Continuous (fun x : Bidual E => x f) := WeakDual.eval_continuous f
    exact isClosed_le (he.comp continuous_fst).abs
      (he.comp (continuous_subtype_val.comp continuous_snd)).abs
  have hi : J '' sol A ⊆ Prod.fst '' S := by
    rintro _ ⟨x, ⟨y, hy, hxy⟩, rfl⟩
    refine ⟨(J x, ⟨J y, subset_closure ⟨y, hy, rfl⟩⟩), ?_, rfl⟩
    intro f hf
    change |f x| ≤ |f y|
    rw [← hf x, ← hf y]
    exact sub_nonneg.mp (by rw [← map_sub]; exact char_pos hf _ (sub_nonneg.mpr hxy))
  intro x hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := closure_minimal hi (isClosedMap_fst_of_compactSpace S hs) hx
  exact ⟨b.val, b.property, fun z hz => extend_upper ha a z fun f hf =>
    (hab f hf).trans (hz f (char_pos hf))⟩
