import OMAStatements.S_mo_476999_c2
import Mathlib

namespace OMA_Helpers

open IsLocalRing AdicCompletion

lemma mem_map_iff {A : Type} [CommRing A] [IsNoetherianRing A] (I J : Ideal A)
    (x : AdicCauchySequence I A) :
    mkₐ I x ∈ J.map (algebraMap A (AdicCompletion I A)) ↔ ∀ n : ℕ, x n ∈ J ⊔ I ^ n := by
  constructor
  · intro h n
    have h1 : J.map (algebraMap A (AdicCompletion I A)) ≤
        (J.map (Ideal.Quotient.mk (I ^ n))).comap (evalₐ I n) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
      exact Ideal.mem_map_of_mem _ ha
    have h2 := h1 h
    rw [Ideal.mem_comap, evalₐ_mkₐ] at h2
    exact (Ideal.mem_quotient_iff_mem_sup).1 h2
  · intro h
    have hex := AdicCompletion.map_exact (I := I) (f := J.subtype) (g := J.mkQ)
      (Submodule.injective_subtype J) (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J)
    have h0 : AdicCompletion.map I J.mkQ (AdicCompletion.mk I A x) = 0 := by
      refine AdicCompletion.ext fun n => ?_
      have h3 : J.mkQ (x n) ∈ (I ^ n • ⊤ : Submodule A (A ⧸ J)) := by
        obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.1 (h n)
        have hj0 : J.mkQ j = 0 := (Submodule.Quotient.mk_eq_zero J).2 hj
        rw [← hjt, map_add, hj0, zero_add]
        have h4 : J.mkQ t = t • J.mkQ 1 := by rw [← map_smul]; simp
        rw [h4]
        exact Submodule.smul_mem_smul ht trivial
      exact (Submodule.Quotient.mk_eq_zero _).2 h3
    obtain ⟨z, hz⟩ := (hex _).1 h0
    obtain ⟨w, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J z
    have key : ∀ w, AdicCompletion.map I J.subtype (AdicCompletion.ofTensorProduct I J w) ∈
        J.map (algebraMap A (AdicCompletion I A)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | tmul r j =>
        rw [AdicCompletion.ofTensorProduct_tmul, map_smul, AdicCompletion.map_of]
        exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem (algebraMap A (AdicCompletion I A)) j.2)
    have := key w
    rw [hz] at this
    exact this

lemma mem_radical_iff {A : Type} [CommRing A] [IsNoetherianRing A] (I J : Ideal A)
    (x : AdicCauchySequence I A) :
    mkₐ I x ∈ (J.map (algebraMap A (AdicCompletion I A))).radical ↔
      ∃ k : ℕ, ∀ n : ℕ, (x n) ^ k ∈ J ⊔ I ^ n := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_pow, mem_map_iff] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← map_pow, mem_map_iff]
    exact hk

lemma isOpenMap_iff {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] :
    IsOpenMap (PrimeSpectrum.comap (algebraMap A B)) ↔
    ∀ (ι : Type) (J : ι → Ideal A), (∀ i, (J i).IsRadical) → ∀ y : B,
      (∀ i, y ∈ ((J i).map (algebraMap A B)).radical) →
        y ∈ ((⨅ i, J i).map (algebraMap A B)).radical := by
  constructor
  · intro ho ι J hJ y hy
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro q ⟨hq, hqp⟩
    by_contra hyq
    have hU := ho _ (PrimeSpectrum.basicOpen y).isOpen
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hU.isClosed_compl
    have hIJ : ∀ i, I ≤ J i := by
      intro i
      rw [← (hJ i).radical, Ideal.radical_eq_sInf]
      refine le_sInf ?_
      rintro p ⟨hp, hpp⟩
      have : (⟨p, hpp⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (I : Set A) := by
        rw [← hI]
        rintro ⟨q', hq', he⟩
        apply hq'
        have hle : (J i).map (algebraMap A B) ≤ q'.asIdeal := by
          rw [Ideal.map_le_iff_le_comap]
          have h5 := congrArg PrimeSpectrum.asIdeal he
          change Ideal.comap _ _ = p at h5
          rw [h5]; exact hp
        exact (Ideal.IsPrime.radical_le_iff q'.2).2 hle (hy i)
      exact this
    have h6 : PrimeSpectrum.comap (algebraMap A B) ⟨q, hqp⟩ ∈
        PrimeSpectrum.zeroLocus (I : Set A) :=
      fun a ha => (Ideal.map_le_iff_le_comap.1 hq) ((le_iInf hIJ) ha)
    rw [← hI] at h6
    exact h6 ⟨⟨q, hqp⟩, hyq, rfl⟩
  · intro h
    have hgd := Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.1
      (inferInstance : Algebra.HasGoingDown A B)
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.isOpenMap_iff]
    rintro _ ⟨y, rfl⟩
    set U : Set (PrimeSpectrum A) := PrimeSpectrum.comap (algebraMap A B) ''
      (PrimeSpectrum.basicOpen y : Set (PrimeSpectrum B)) with hUdef
    have h1 := h {p : PrimeSpectrum A // p ∉ U} (fun p => p.1.asIdeal)
      (fun p => p.1.2.isRadical) y (by
        rintro ⟨p, hp⟩
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro q ⟨hq, hqp⟩
        by_contra hyq
        apply hp
        have hs : p ⤳ PrimeSpectrum.comap (algebraMap A B) ⟨q, hqp⟩ :=
          (PrimeSpectrum.le_iff_specializes _ _).1 (Ideal.map_le_iff_le_comap.1 hq)
        obtain ⟨P, hPs, hPe⟩ := hgd hs
        exact ⟨P, fun hyP => hyq ((PrimeSpectrum.le_iff_specializes _ _).2 hPs hyP), hPe⟩)
    rw [← isClosed_compl_iff, PrimeSpectrum.isClosed_iff_zeroLocus_ideal]
    refine ⟨⨅ p : {p : PrimeSpectrum A // p ∉ U}, p.1.asIdeal, ?_⟩
    ext p
    constructor
    · intro hp
      exact iInf_le (fun p : {p : PrimeSpectrum A // p ∉ U} => p.1.asIdeal) ⟨p, hp⟩
    · rintro hp ⟨q, hyq, rfl⟩
      exact hyq ((Ideal.IsPrime.radical_le_iff q.2).2 (Ideal.map_le_iff_le_comap.2 hp) h1)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_476999_c2.main := by
  intro A _ _ _
  haveI : Module.Flat A (AdicCompletion (IsLocalRing.maximalIdeal A) A) :=
    AdicCompletion.flat_of_isNoetherian _
  rw [OMA_Helpers.isOpenMap_iff]
  constructor
  · intro h ι J hJ x hx
    rw [← OMA_Helpers.mem_radical_iff]
    exact h ι J hJ _ fun i => (OMA_Helpers.mem_radical_iff _ _ _).2 (hx i)
  · intro h ι J hJ y hy
    obtain ⟨x, rfl⟩ : ∃ x, AdicCompletion.mkₐ (IsLocalRing.maximalIdeal A) x = y :=
      AdicCompletion.mk_surjective _ _ y
    rw [OMA_Helpers.mem_radical_iff]
    exact h ι J hJ x fun i => (OMA_Helpers.mem_radical_iff _ _ _).1 (hy i)
