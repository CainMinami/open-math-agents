import OMAStatements.S_mo_26250_c2

open OMA.S_mo_26250_c2

theorem OMA.solution : type_of% @OMA.S_mo_26250_c2.main := by
  intro R S _ _ _ _ f hf
  let g := Units.map f.toMonoidHom
  let q := QuotientGroup.mk' (W R)
  have test (u : Rˣ) : q u ∈ (K₁map f).ker ↔ u ∈ (W S).comap g := by
    change (↑(g u) : Sˣ ⧸ W S) = 1 ↔ g u ∈ W S
    exact QuotientGroup.eq_one_iff _
  have kernel : (K₁map f).ker = ((W S).comap g).map q := by
    ext x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (W R) x
    constructor
    · exact fun h => ⟨u, (test u).mp h, rfl⟩
    · rintro ⟨v, hv, he⟩
      rw [← he]
      exact (test v).mpr hv
  refine ⟨kernel, ?_⟩
  have hg : Function.Injective g := Units.map_injective (f := f.toMonoidHom) hf
  have hq : q.ker = W R := by
    ext u
    exact QuotientGroup.eq_one_iff u
  have inc : W R ≤ (W S).comap g := by
    intro u hu
    apply (test u).mp
    have e : q u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    rw [e]
    exact Subgroup.one_mem _
  rw [← MonoidHom.ker_eq_bot_iff, kernel, Subgroup.map_eq_bot_iff, hq,
    ← Subgroup.map_comap_eq]
  constructor
  · intro h
    exact congrArg (Subgroup.map g) (le_antisymm h inc)
  · intro h
    exact (Subgroup.map_le_map_iff_of_injective hg).mp h.le
