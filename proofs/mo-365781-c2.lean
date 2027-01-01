import OMAStatements.S_mo_365781_c2

open OMA.S_mo_365781_c2 PrimeSpectrum Set

namespace OMA.S_mo_365781_c2

variable {R : Type} [CommRing R]

-- Localizing at P makes P the radical of the extended ideal.
private lemma separator {I P : Ideal R} (hp : P ∈ I.minimalPrimes)
    {x : R} (hx : x ∈ P) : ∃ y ∉ P, y * x ∈ I.radical := by
  let : P.IsPrime := hp.1.1
  let A := Localization.AtPrime P
  have h := Ideal.mem_map_of_mem (algebraMap R A) hx
  rw [← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A P I hp,
      ← IsLocalization.map_radical P.primeCompl A,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A] at h
  exact h

private lemma largeFamily (I : Ideal R) (hi : I.minimalPrimes.Infinite) :
    ∃ s : Set (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ s.Infinite ∧ s ⊆ exceptions s := by
  classical
  let f : I.minimalPrimes → PrimeSpectrum R := fun p => ⟨p.val, p.property.1.1⟩
  let : TopologicalSpace I.minimalPrimes := TopologicalSpace.induced f inferInstance
  let : Infinite I.minimalPrimes := hi.to_subtype
  let : T2Space I.minimalPrimes := by
    constructor
    intro p q hpq
    have hn : ¬ p.val ≤ q.val :=
      fun h => hpq (Subtype.ext (le_antisymm h (q.property.2 p.property.1 h)))
    obtain ⟨x, hxp, hxq⟩ := Set.not_subset.mp (show ¬ (p.val : Set R) ⊆ q.val from hn)
    obtain ⟨y, hyp, hyx⟩ := separator p.property hxp
    refine ⟨f ⁻¹' ↑(basicOpen y), f ⁻¹' ↑(basicOpen x),
      ⟨_, (basicOpen y).isOpen, rfl⟩, ⟨_, (basicOpen x).isOpen, rfl⟩,
      hyp, hxq, disjoint_left.mpr ?_⟩
    intro r hry hrx
    have hr := r.property.1.1
    exact (hr.mem_or_mem (hr.radical_le_iff.mpr r.property.1.2 hyx)).elim hry hrx
  obtain ⟨U, hU, ho, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint I.minimalPrimes
  choose p hp using fun n => (hU n).nonempty
  let g : ℕ → Ideal R := fun n => (p n).val
  have inj : Function.Injective g := by
    intro i j hij
    have e : p i = p j := Subtype.ext hij
    exact hd.eq (not_disjoint_iff.mpr ⟨p i, hp i, e.symm ▸ hp j⟩)
  refine ⟨range g, ?_, infinite_range_of_injective inj, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (p n).property.1.1
  rintro _ ⟨n, rfl⟩
  obtain ⟨V, hV, he⟩ := ho n
  have hv : f (p n) ∈ V := show p n ∈ f ⁻¹' V from he.symm ▸ hp n
  obtain ⟨_, ⟨x, rfl⟩, hx, hsub⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp hV _ hv
  refine ⟨mem_range_self n, x, hx, ?_⟩
  rintro _ ⟨m, rfl⟩ hne
  by_contra h
  have hm : p m ∈ U n := he ▸ (show p m ∈ f ⁻¹' V from hsub (show f (p m) ∈ basicOpen x from h))
  exact hne (congrArg g (hd.eq (not_disjoint_iff.mpr ⟨p m, hp m, hm⟩)))

end OMA.S_mo_365781_c2

theorem OMA.solution : type_of% @OMA.S_mo_365781_c2.main := by
  intro R inst
  constructor
  · intro H I
    by_contra hi
    obtain ⟨s, hs, hi', he⟩ := largeFamily I hi
    exact hi' ((H s hs hi').subset he)
  intro H s hs _
  apply (H (sInf s)).subset
  rintro P ⟨hp, x, hx, hrest⟩
  refine ⟨⟨hs P hp, sInf_le hp⟩, ?_⟩
  intro Q hq hle a ha
  have hm : x * a ∈ sInf s := by
    apply Ideal.mem_sInf.mpr
    intro J hj
    by_cases e : J = P
    · subst J
      exact P.mul_mem_left x ha
    exact J.mul_mem_right a (hrest J hj e)
  exact (hq.1.mem_or_mem (hq.2 hm)).resolve_left (fun h => hx (hle h))
