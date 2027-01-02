import OMAStatements.S_mo_130313_c2

open OMA.S_mo_130313_c2

private lemma primeSpectrum_trivSqZeroExt_equiv {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    Nonempty (PrimeSpectrum (TrivSqZeroExt R M) ≃ PrimeSpectrum R) := by
  let f : TrivSqZeroExt R M →+* R := TrivSqZeroExt.fstHom R R M
  have hsurj : Function.Surjective f := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  let toFun : PrimeSpectrum (TrivSqZeroExt R M) → PrimeSpectrum R :=
    fun p => ⟨p.asIdeal.map f, Ideal.map_isPrime_of_surjective hsurj (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hsq : x ^ 2 = 0 := by
        have hfst : x.fst = 0 := hx
        ext <;> simp [pow_two, hfst]
      exact p.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ p.asIdeal.zero_mem))⟩
  let invFun : PrimeSpectrum R → PrimeSpectrum (TrivSqZeroExt R M) :=
    PrimeSpectrum.comap f
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · intro p
    apply PrimeSpectrum.ext
    change (p.asIdeal.map f).comap f = p.asIdeal
    rw [Ideal.comap_map_of_surjective f hsurj]
    refine sup_eq_left.mpr fun x hx => ?_
    have hfst : x.fst = 0 := hx
    have hsq : x ^ 2 = 0 := by ext <;> simp [pow_two, hfst]
    exact p.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ p.asIdeal.zero_mem)
  · intro q
    apply PrimeSpectrum.ext
    exact Ideal.map_comap_of_surjective f hsurj q.asIdeal

private lemma card_trivSqZeroExt_finsupp {R α : Type} [CommRing R] [Countable R] [Nontrivial R]
    [Infinite α] :
    Cardinal.mk (TrivSqZeroExt R (α →₀ R)) = Cardinal.mk α := by
  have heq : TrivSqZeroExt R (α →₀ R) ≃ R × (α →₀ R) :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [Cardinal.mk_congr heq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  have hfin : Cardinal.mk (α →₀ R) = Cardinal.mk α := by
    refine le_antisymm ?_ ?_
    · have hgraph : Function.Injective (fun f : α →₀ R => f.graph) := by
        intro f g h
        dsimp only at h
        ext a
        by_cases ha : f a = 0
        · rw [ha]
          by_contra hga
          have hmem : (a, g a) ∈ g.graph := Finsupp.mem_graph_iff.mpr ⟨rfl, Ne.symm hga⟩
          rw [← h, Finsupp.mem_graph_iff] at hmem
          exact hga (ha.symm.trans hmem.1)
        · have hmem : (a, f a) ∈ f.graph := Finsupp.mem_graph_iff.mpr ⟨rfl, ha⟩
          rw [h, Finsupp.mem_graph_iff] at hmem
          exact hmem.1.symm
      have hle := Cardinal.mk_le_of_injective hgraph
      rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hle
      have hR : Cardinal.mk R ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      have hα : Cardinal.aleph0 ≤ Cardinal.mk α := Cardinal.aleph0_le_mk α
      have hne : Cardinal.mk R ≠ 0 := Cardinal.mk_ne_zero R
      rw [Cardinal.mul_eq_max_of_aleph0_le_left hα hne] at hle
      exact hle.trans (max_le le_rfl (hR.trans hα))
    · exact Cardinal.mk_le_of_injective (f := fun a : α => Finsupp.single a (1 : R))
        (Finsupp.single_left_injective one_ne_zero)
  rw [hfin]
  have hR : Cardinal.mk R ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hα : Cardinal.aleph0 ≤ Cardinal.mk α := Cardinal.aleph0_le_mk α
  have hne : Cardinal.mk R ≠ 0 := Cardinal.mk_ne_zero R
  rw [Cardinal.mul_eq_max_of_aleph0_le_right hne hα]
  exact max_eq_right (hR.trans hα)

private lemma natCard_primeSpectrum_fin_rat (n : ℕ) :
    Nat.card (PrimeSpectrum (Fin n → ℚ)) = n := by
  let toFun : Fin n → PrimeSpectrum (Fin n → ℚ) :=
    fun i => PrimeSpectrum.comap (Pi.evalRingHom (fun _ : Fin n => ℚ) i) ⟨⊥, Ideal.isPrime_bot⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    by_contra hne
    have hmem : (Pi.single i (1 : ℚ) : Fin n → ℚ) ∈ (toFun j).asIdeal := by
      change (Pi.single i (1 : ℚ) : Fin n → ℚ) j = 0
      exact Pi.single_eq_of_ne (Ne.symm hne) 1
    rw [← hij] at hmem
    change (Pi.single i (1 : ℚ) : Fin n → ℚ) i = 0 at hmem
    simp at hmem
  have hsurj : Function.Surjective toFun := by
    intro p
    have h1 : (∑ i : Fin n, Pi.single i (1 : ℚ)) = 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hex : ∃ i : Fin n, Pi.single i (1 : ℚ) ∉ p.asIdeal := by
      by_contra hall
      push Not at hall
      have hsum : (∑ i : Fin n, Pi.single i (1 : ℚ)) ∈ p.asIdeal := p.asIdeal.sum_mem fun i _ => hall i
      rw [h1] at hsum
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hsum isUnit_one)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, PrimeSpectrum.ext ?_⟩
    ext x
    change x i = 0 ↔ x ∈ p.asIdeal
    constructor
    · intro hxi
      have hmul : x * Pi.single i (1 : ℚ) = 0 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Pi.single_eq_of_ne hj]
      rcases p.isPrime.mem_or_mem (hmul.symm ▸ p.asIdeal.zero_mem) with hx | h1'
      · exact hx
      · exact (hi h1').elim
    · intro hx
      by_contra hxi
      have hmul : Pi.single i (x i)⁻¹ * x = Pi.single i (1 : ℚ) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [inv_mul_cancel₀ hxi]
        · simp [Pi.single_eq_of_ne hj]
      exact hi (hmul ▸ p.asIdeal.mul_mem_left _ hx)
  rw [← Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩), Nat.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_130313_c2.main := by
  intro α _
  constructor
  · have _ : Countable (PrimeSpectrum ℤ) := Function.Injective.countable
      (f := fun p : PrimeSpectrum ℤ => Submodule.IsPrincipal.generator p.asIdeal) fun p q h =>
        PrimeSpectrum.ext (by
          dsimp only at h
          rw [← Ideal.span_singleton_generator p.asIdeal,
              ← Ideal.span_singleton_generator q.asIdeal, h])
    have _ : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
    have _ : Infinite (PrimeSpectrum ℤ) := Infinite.of_injective
      (fun p : {p : ℕ // p.Prime} =>
        (⟨Ideal.span {(p.1 : ℤ)},
          (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).2
            (Nat.prime_iff_prime_int.1 p.2)⟩ : PrimeSpectrum ℤ))
      fun p q h => Subtype.ext <| by
        have h1 : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} :=
          congrArg PrimeSpectrum.asIdeal h
        simpa [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] using h1
    obtain ⟨e⟩ := primeSpectrum_trivSqZeroExt_equiv (R := ℤ) (M := α →₀ ℤ)
    exact ⟨TrivSqZeroExt ℤ (α →₀ ℤ), inferInstance, card_trivSqZeroExt_finsupp,
      Function.Injective.countable e.injective,
      Infinite.of_injective e.symm e.symm.injective⟩
  · intro n hn
    have _ : Nontrivial (Fin n → ℚ) := by
      have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      infer_instance
    obtain ⟨e⟩ := primeSpectrum_trivSqZeroExt_equiv (R := Fin n → ℚ) (M := α →₀ (Fin n → ℚ))
    refine ⟨TrivSqZeroExt (Fin n → ℚ) (α →₀ (Fin n → ℚ)), inferInstance,
      card_trivSqZeroExt_finsupp, ?_⟩
    rw [Nat.card_congr e, natCard_primeSpectrum_fin_rat]
