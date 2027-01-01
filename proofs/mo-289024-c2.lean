import OMAStatements.S_mo_289024_c2

open OMA.S_mo_289024_c2 NumberField

private theorem odd_of_squares (G : Type) [CommGroup G] [Group.FG G]
    (hs : Function.Surjective (fun x : G => x ^ 2)) : Odd (Nat.card G) := by
  have hf : Finite G := by
    obtain ⟨ι, j, fi, fj, p, hp, e, ⟨f⟩⟩ :=
      CommGroup.equiv_free_prod_prod_multiplicative_zmod G
    have : IsEmpty j := by
      constructor
      intro i
      obtain ⟨x, hx⟩ := hs (f.symm (fun _ => Multiplicative.ofAdd (1 : ℤ), 1))
      have h := congrArg f hx
      rw [map_pow, f.apply_symm_apply, sq] at h
      have hh : ((f x).1 i).toAdd + ((f x).1 i).toAdd = (1 : ℤ) :=
        congrArg (fun z => (z.1 i).toAdd) h
      omega
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact Finite.of_injective f f.injective
  have hi := Finite.injective_iff_surjective.mpr hs
  let := Fintype.ofFinite G
  by_contra h
  rw [Nat.not_odd_iff_even, even_iff_two_dvd, Nat.card_eq_fintype_card] at h
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h
  have he := pow_orderOf_eq_one g
  rw [hg] at he
  have h1 : g = 1 := hi (he.trans (one_pow 2).symm)
  simp [h1] at hg


private theorem parity (G : Type) [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Odd H.index ↔ H ⊔ (powMonoidHom (α := G) 2).range = ⊤ := by
  constructor
  · rintro ⟨k, hk⟩
    apply top_unique
    intro x _
    have hx := H.pow_index_mem x
    rw [hk, pow_succ, mul_comm 2, pow_mul] at hx
    exact Subgroup.mem_sup.mpr ⟨_, hx, _, ⟨(x ^ k)⁻¹, rfl⟩, by
      change (x ^ k) ^ 2 * x * (x ^ k)⁻¹ ^ 2 = x
      rw [inv_pow, mul_right_comm, mul_inv_cancel, one_mul]⟩
  · intro h
    rw [Subgroup.index_eq_card]
    apply odd_of_squares
    intro v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H v
    have hx : x ∈ H ⊔ (powMonoidHom (α := G) 2).range := h.symm ▸ Subgroup.mem_top x
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
    refine ⟨QuotientGroup.mk' H b, ?_⟩
    have he : QuotientGroup.mk' H a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [map_mul, he, one_mul]
    exact (map_pow (QuotientGroup.mk' H) b 2).symm

private theorem test (K : Type) [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    Odd (orbitGroup K u ⊔ NumberField.Units.torsion K).index ↔
      QuotientGroup.mk' (base K) u ∉ covered K := by
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  rw [parity, sup_assoc]
  let q := QuotientGroup.mk' (base K)
  change orbitGroup K u ⊔ base K = ⊤ ↔ q u ∉ covered K
  conv_lhs => lhs; rhs; rw [← QuotientGroup.ker_mk' (base K)]
  rw [← Subgroup.comap_map_eq]
  constructor
  · rintro h ⟨B, hB, hb⟩
    have hl : (orbitGroup K u).map q ≤ B := by
      apply Subgroup.map_le_iff_le_comap.mpr
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨σ, rfl⟩
      exact hb σ
    apply hB
    apply top_unique
    intro v _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (base K) v
    apply hl
    change x ∈ ((orbitGroup K u).map q).comap q
    rw [h]
    exact Subgroup.mem_top _
  · intro h
    have he : (orbitGroup K u).map q = ⊤ := by
      by_contra hn
      apply h
      refine ⟨_, hn, fun σ => ?_⟩
      exact ⟨act K σ u, Subgroup.subset_closure ⟨σ, rfl⟩, rfl⟩
    change ((orbitGroup K u).map q).comap q = ⊤
    rw [he, Subgroup.comap_top]

theorem OMA.solution : type_of% @OMA.S_mo_289024_c2.main := by
  intro K _ _ _
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have : (powMonoidHom (α := (𝓞 K)ˣ) 2).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (by decide)
  have : Finite (V K) := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_of_le (show (powMonoidHom (α := (𝓞 K)ˣ) 2).range ≤ base K
      from le_sup_right))
  constructor
  · rintro ⟨u, _, hu⟩
    exact Set.ncard_lt_card ((Set.ne_univ_iff_exists_notMem _).mpr ⟨_, (test K u).mp hu⟩)
  · intro hc
    have hn : covered K ≠ Set.univ := by
      intro h
      rw [h, Set.ncard_univ] at hc
      exact lt_irrefl _ hc
    obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (base K) v
    have hu := (test K u).mpr hv
    refine ⟨u, ?_, hu⟩
    intro x
    let H := orbitGroup K u ⊔ NumberField.Units.torsion K
    obtain ⟨a, ha, b, hb, he⟩ := Subgroup.mem_sup.mp (H.pow_index_mem x)
    obtain ⟨n, hn, he'⟩ := ((CommGroup.mem_torsion b).mp hb).exists_pow_eq_one
    refine ⟨H.index * n, Nat.mul_pos hu.pos hn, ?_⟩
    rw [pow_mul, ← he, mul_pow, he', mul_one]
    exact (orbitGroup K u).pow_mem ha _
