import OMAStatements.S_mo_476999_c2

open PrimeSpectrum IsLocalRing AdicCompletion

namespace CompletionCriterion

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

private theorem extended (J : Ideal A) (x : AdicCauchySequence (maximalIdeal A) A) :
    mkₐ (maximalIdeal A) x ∈ J.map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ↔ ∀ n : ℕ, x n ∈ J ⊔ (maximalIdeal A) ^ n := by
  constructor
  · intro hx n
    let : Module.FaithfullyFlat A (AdicCompletion (maximalIdeal A) A) := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hd : (algebraMap A (AdicCompletion (maximalIdeal A) A)) (x n) - mkₐ (maximalIdeal A) x ∈ ((maximalIdeal A) ^ n).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by
      rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
        pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing, LinearMap.mem_ker,
        _root_.map_sub]
      exact sub_self _
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := (AdicCompletion (maximalIdeal A) A)) (J ⊔ (maximalIdeal A) ^ n),
      Ideal.mem_comap, Ideal.map_sup]
    exact Submodule.mem_sup.mpr ⟨_, hx, _, hd, by abel⟩
  · intro h
    have hz : AdicCompletion.map (maximalIdeal A) J.mkQ (mkₐ (maximalIdeal A) x) = 0 := by
      change AdicCompletion.map (maximalIdeal A) J.mkQ (AdicCompletion.mk (maximalIdeal A) A x) = 0
      rw [map_mk]
      apply mk_zero_of
      refine ⟨0, fun n _ => ⟨n, le_rfl, n, le_rfl, ?_⟩⟩
      change J.mkQ (x n) ∈ ((maximalIdeal A) ^ n • ⊤ : Submodule A (A ⧸ J))
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (h n)
      rw [← he, map_add, show J.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero J).mpr ha,
        zero_add]
      have e : J.mkQ b = b • J.mkQ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem_smul hb Submodule.mem_top
    obtain ⟨y, hy⟩ := (AdicCompletion.map_exact (I := (maximalIdeal A)) (Submodule.injective_subtype J)
      (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective _).mp hz
    rw [← hy]
    clear hy
    obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite (maximalIdeal A) J y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
    | tmul r a =>
      rw [ofTensorProduct_tmul, map_smul, map_of]
      exact (J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).smul_mem r (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion (maximalIdeal A) A)) a.property)

private theorem test (J : Ideal A) (x : AdicCauchySequence (maximalIdeal A) A) :
    mkₐ (maximalIdeal A) x ∈ (J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).radical ↔ ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ J ⊔ (maximalIdeal A) ^ n := by
  change (∃ k : ℕ, (mkₐ (maximalIdeal A) x) ^ k ∈ J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) ↔ _
  simp_rw [← map_pow, extended]
  rfl

omit [IsNoetherianRing A] in
private theorem preV (J : Ideal A) :
    comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' zeroLocus (J : Set A) = zeroLocus (J.map (algebraMap A (AdicCompletion (maximalIdeal A) A)) : Set (AdicCompletion (maximalIdeal A) A)) := by
  rw [preimage_comap_zeroLocus, ← zeroLocus_span]
  rfl

private theorem family {ι : Type} (J : ι → Ideal A) (hJ : ∀ i, (J i).IsRadical) :
    (comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' closure (⋃ i, zeroLocus (J i : Set A)) ⊆
      closure (comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' (⋃ i, zeroLocus (J i : Set A)))) ↔
    ∀ x : AdicCauchySequence (maximalIdeal A) A,
      (∀ i, ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ J i ⊔ (maximalIdeal A) ^ n) →
      ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ (⨅ i, J i) ⊔ (maximalIdeal A) ^ n := by
  have he : vanishingIdeal (⋃ i, zeroLocus (J i : Set A)) = ⨅ i, J i := by
    rw [vanishingIdeal_iUnion]
    exact iInf_congr fun i => (vanishingIdeal_zeroLocus_eq_radical _).trans (hJ i).radical
  rw [← zeroLocus_vanishingIdeal_eq_closure, he, preV, Set.preimage_iUnion,
    ← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_iUnion]
  simp_rw [preV, vanishingIdeal_zeroLocus_eq_radical, zeroLocus_subset_zeroLocus_iff]
  constructor
  · intro h x hx
    exact (test _ x).mp (h ((Submodule.mem_iInf _).mpr fun i => (test _ x).mpr (hx i)))
  · intro h b hb
    obtain ⟨x, rfl⟩ := mk_surjective (maximalIdeal A) A b
    exact (test _ x).mpr (h x fun i => (test _ x).mp ((Submodule.mem_iInf _).mp hb i))

private theorem open_of_family
    (h : ∀ (ι : Type) (J : ι → Ideal A), (∀ i, (J i).IsRadical) →
      comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' closure (⋃ i, zeroLocus (J i : Set A)) ⊆
        closure (comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' (⋃ i, zeroLocus (J i : Set A)))) :
    IsOpenMap (comap (algebraMap A (AdicCompletion (maximalIdeal A) A))) := by
  have hg : GeneralizingMap (comap (algebraMap A (AdicCompletion (maximalIdeal A) A))) :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  intro U hU
  let S := (comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) '' U)ᶜ
  let J : S → Ideal A := fun p => p.val.asIdeal
  have e : (⋃ p : S, zeroLocus (J p : Set A)) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hp
      rintro ⟨b, hb, rfl⟩
      have hs : q.val ⤳ comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) b := (le_iff_specializes _ _).mp hq
      obtain ⟨c, hc, he⟩ := hg hs
      exact q.property ⟨c, hc.mem_open hU hb, he⟩
    · intro hp
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Set.Subset.rfl⟩
  have hs := h S J (fun p => p.val.isPrime.isRadical)
  rw [e] at hs
  have hc : closure S ⊆ S := by
    intro p hp
    rintro ⟨b, hb, rfl⟩
    have sub : comap (algebraMap A (AdicCompletion (maximalIdeal A) A)) ⁻¹' S ⊆ Uᶜ := fun c hc hu => hc ⟨c, hu, rfl⟩
    exact (hU.isClosed_compl.closure_subset_iff.mpr sub) (hs hp) hb
  exact isClosed_compl_iff.mp (closure_eq_iff_isClosed.mp (Set.Subset.antisymm hc subset_closure))

end CompletionCriterion

theorem OMA.solution : type_of% @OMA.S_mo_476999_c2.main := by
  intro A _ _ _
  constructor
  · intro h ι J hJ
    exact (CompletionCriterion.family J hJ).mp h.preimage_closure_subset_closure_preimage
  · intro h
    exact CompletionCriterion.open_of_family fun ι J hJ =>
      (CompletionCriterion.family J hJ).mpr (h ι J hJ)

