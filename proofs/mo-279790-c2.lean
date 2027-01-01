import OMAStatements.S_mo_279790_c2

open IntermediateField TensorProduct OMA.S_mo_279790_c2

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem fgInside [Algebra.EssFiniteType k L] (K : IntermediateField k L) : K.FG := by
  classical
  have : IsNoetherianRing (L ⊗[k] L) := Algebra.EssFiniteType.isNoetherianRing L _
  let d : L → L ⊗[k] L := fun x => x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := L ⊗[k] L) (d '' (K : Set L))).mp (IsNoetherian.noetherian _)
  choose a ha ea using fun y : s => hs y.property
  let u := Finset.univ.image a
  let E := adjoin k (u : Set L)
  refine ⟨u, le_antisymm (adjoin_le_iff.mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha y
  intro x hx
  let f := Algebra.TensorProduct.mapOfCompatibleSMul E k k L L
  have h : Submodule.span (L ⊗[k] L) (s : Set (L ⊗[k] L)) ≤ RingHom.ker f := by
    apply Submodule.span_le.mpr
    intro y hy
    change y ∈ RingHom.ker f
    rw [← show d (a ⟨y, hy⟩) = y from ea ⟨y, hy⟩, RingHom.mem_ker]
    simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul, sub_eq_zero]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul
      (⟨a ⟨y, hy⟩, subset_adjoin k _ (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)⟩ : E)
  rw [← he] at h
  have hx' := RingHom.mem_ker.mp (h (Submodule.subset_span (Set.mem_image_of_mem d hx)))
  simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul, sub_eq_zero] at hx'
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : L) ≠ 0)
  have eq := congrArg (fun z => TensorProduct.lid E L (TensorProduct.map p LinearMap.id z)) hx'
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, hp, map_one, one_mul,
    Algebra.smul_def, mul_one] at eq
  change x ∈ E
  rw [← eq]
  exact (p x).property

private theorem simpleDegree {t : L} (ht : Transcendental k t) :
    Algebra.trdeg k (adjoin k {t}) = 1 := by
  let F := adjoin k {t}
  let y : F := ⟨t, mem_adjoin_simple_self k t⟩
  have hy : adjoin k {y} = ⊤ := by
    apply lift_injective F
    rw [lift_adjoin_simple, lift_top]
  have : Algebra.IsAlgebraic (Algebra.adjoin k {y}) F := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [hy, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  apply le_antisymm
  · simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k {y}
  · apply Cardinal.one_le_iff_ne_zero.mpr
    intro h
    exact ht (IntermediateField.isAlgebraic_iff.mp ((trdeg_eq_zero_iff.mp h).isAlgebraic y))

private theorem towerDegree (F : IntermediateField k L) (E : IntermediateField F L) :
    Algebra.trdeg k F + Algebra.trdeg F E = Algebra.trdeg k (E.restrictScalars k) := by
  have : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  exact trdeg_add_eq k F (A := E)

private theorem interval {t : L} (ht : Transcendental k t) (K : IntermediateField k L) :
    (t ∈ K ∧ Algebra.trdeg k K = 1) ↔ adjoin k {t} ≤ K ∧ K ≤ envelope k t := by
  rw [adjoin_simple_le_iff]
  apply and_congr_right
  intro h
  let F := adjoin k {t}
  let E := extendScalars (show F ≤ K from adjoin_simple_le_iff.mpr h)
  change Algebra.trdeg k (E.restrictScalars k) = 1 ↔ E ≤ algebraicClosure F L
  rw [le_algebraicClosure_iff, ← trdeg_eq_zero_iff]
  have he : Algebra.trdeg k F + Algebra.trdeg F E = Algebra.trdeg k (E.restrictScalars k) :=
    towerDegree F E
  rw [← he, show Algebra.trdeg k F = 1 from simpleDegree ht, add_comm]
  constructor
  · intro e
    apply bot_unique
    apply Cardinal.add_one_le_add_one_iff.mp
    simpa using e.le
  · intro e
    rw [e, zero_add]

private theorem parameter (K : IntermediateField k L) (h : Algebra.trdeg k K = 1) :
    ∃ t : L, Transcendental k t ∧ t ∈ K := by
  have := trdeg_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
  exact ⟨x, fun e => hx (IntermediateField.isAlgebraic_iff.mpr e), x.property⟩

private theorem base_le (k : Type) [Field k] [Algebra k L] (t : L) :
    adjoin k {t} ≤ envelope k t := by
  intro x hx
  exact (algebraicClosure (adjoin k {t}) L).algebraMap_mem (⟨x, hx⟩ : adjoin k {t})

theorem OMA.solution : type_of% @OMA.S_mo_279790_c2.main := by
  intro k L _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, interval ht⟩
    have : Algebra.EssFiniteType (adjoin k {t}) L := .of_comp k _ _
    have := essFiniteType_iff.mpr (fgInside (algebraicClosure (adjoin k {t}) L))
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  · intro K hK
    obtain ⟨t, ht, h⟩ := parameter K hK
    have hM := ((interval ht (envelope k t)).mpr ⟨base_le k t, le_rfl⟩).2
    have hKM := ((interval ht K).mp ⟨h, hK⟩).2
    have greatest : ∀ N : IntermediateField k L, Algebra.trdeg k N = 1 → K ≤ N →
        N ≤ envelope k t := fun N hn le => ((interval ht N).mp ⟨le h, hn⟩).2
    exact ⟨envelope k t, ⟨hM, hKM, greatest⟩,
      fun N hn => le_antisymm (greatest N hn.1 hn.2.1) (hn.2.2 _ hM hKM)⟩
  · intro K
    constructor
    · intro hK
      obtain ⟨t, ht, h⟩ := parameter K hK
      obtain ⟨s, hs⟩ := fgInside K
      have le := ((interval ht K).mp ⟨h, hK⟩).2
      have sub : (s : Set L) ⊆ K := adjoin_le_iff.mp hs.le
      refine ⟨t, s, ht, fun x hx => mem_algebraicClosure_iff.mp (le (sub hx)), ?_⟩
      apply le_antisymm
      · exact hs.ge.trans (adjoin_le_iff.mpr fun x hx => subset_adjoin k _ (.inr hx))
      · exact adjoin_le_iff.mpr (Set.insert_subset h sub)
    · rintro ⟨t, s, ht, hs, rfl⟩
      apply ((interval ht _).mpr ?_).2
      refine ⟨adjoin_simple_le_iff.mpr (subset_adjoin k _ (Set.mem_insert t _)), ?_⟩
      apply adjoin_le_iff.mpr
      exact Set.insert_subset (adjoin_simple_le_iff.mp (base_le k t))
        (fun x hx => mem_algebraicClosure_iff.mpr (hs x hx))
