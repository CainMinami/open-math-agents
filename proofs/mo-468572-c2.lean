import OMAStatements.S_mo_468572_c2

open WeakDual

theorem OMA.solution : type_of% @OMA.S_mo_468572_c2.main := by
  intro A _ _ _
  have maximal (φ : characterSpace ℂ A) : (RingHom.ker φ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ fun z =>
      ⟨algebraMap ℂ A z, AlgHomClass.commutes φ z⟩
  have eval (φ : characterSpace ℂ A) (x : A) (z : ℂ) :
      x - algebraMap ℂ A z ∈ RingHom.ker φ ↔ φ x = z := by
    rw [RingHom.mem_ker, map_sub, AlgHomClass.commutes, sub_eq_zero]
    rfl
  have kernels (I : Ideal A) :
      I.IsMaximal ↔ ∃! φ : characterSpace ℂ A, RingHom.ker φ = I := by
    constructor
    · intro hI
      let φ := I.toCharacterSpace
      have hφ : RingHom.ker φ = I :=
        (hI.eq_of_le (RingHom.ker_ne_top φ) fun _ ha =>
          I.toCharacterSpace_apply_eq_zero_of_mem ha).symm
      refine ⟨φ, hφ, fun ψ hψ => ?_⟩
      apply CharacterSpace.equivAlgHom.injective
      apply AlgHom.ext
      intro x
      change ψ x = φ x
      rw [← eval, hψ, ← hφ]
      exact (eval φ x _).mpr rfl
    · rintro ⟨φ, rfl, _⟩
      exact maximal φ
  have closedPoint (p : PrimeSpectrum A) :
      IsClosed ({p} : Set (PrimeSpectrum A)) ↔
        ∃! φ : characterSpace ℂ A, RingHom.ker φ = p.asIdeal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).trans (kernels _)
  have specialize (p : PrimeSpectrum A) :
      ∃ q : PrimeSpectrum A, p ⤳ q ∧ IsClosed ({q} : Set (PrimeSpectrum A)) := by
    obtain ⟨M, hM, hle⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨M, hM.isPrime⟩, (PrimeSpectrum.le_iff_specializes _ _).mp hle,
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hM⟩
  refine ⟨kernels, closedPoint, specialize, fun x z => ?_⟩
  have toClosed (hz : z ∈ spectrum ℂ x) :
      ∃ q : PrimeSpectrum A, IsClosed ({q} : Set (PrimeSpectrum A)) ∧
        x - algebraMap ℂ A z ∈ q.asIdeal := by
    obtain ⟨φ, hφ⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
    exact ⟨⟨RingHom.ker φ, (maximal φ).isPrime⟩,
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximal φ),
      (eval φ x z).mpr hφ⟩
  have fromPrime (p : PrimeSpectrum A) (hp : x - algebraMap ℂ A z ∈ p.asIdeal) :
      z ∈ spectrum ℂ x := by
    obtain ⟨q, hs, hc⟩ := specialize p
    have hle : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.le_iff_specializes p q).mpr hs
    obtain ⟨φ, hφ, _⟩ := (closedPoint q).mp hc
    exact CharacterSpace.mem_spectrum_iff_exists.mpr
      ⟨φ, (eval φ x z).mp (hφ.symm ▸ hle hp)⟩
  refine ⟨?_, ⟨?_, fun ⟨p, hp⟩ => fromPrime p hp⟩,
    ⟨toClosed, fun ⟨p, _, hp⟩ => fromPrime p hp⟩⟩
  · constructor
    · intro hz
      obtain ⟨φ, hφ⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
      exact ⟨CharacterSpace.equivAlgHom φ, hφ⟩
    · rintro ⟨φ, rfl⟩
      exact AlgHom.apply_mem_spectrum φ x
  · intro hz
    obtain ⟨p, _, hp⟩ := toClosed hz
    exact ⟨p, hp⟩
