import OMAStatements.S_mo_183054_c2

open CategoryTheory OMA.S_mo_183054_c2

section
variable {C : Type 1} [Category.{0} C] [Preadditive C] {A B X Y : C}
  {i : A ⟶ B} {p : X ⟶ Y}

private theorem weak_iff_tests :
    Weak i p ↔ ReflectsExtension i p ∧ OntoKernel i p := by
  constructor
  · intro h
    constructor
    · rintro u ⟨v, hv⟩
      obtain ⟨d, hd, _⟩ := h u v hv.symm
      exact ⟨d, hd⟩
    · intro v hv
      exact h 0 v (by simp [hv])
  · rintro ⟨reflects, onto⟩ u v sq
    obtain ⟨d, hd⟩ := reflects u ⟨v, sq.symm⟩
    have hz : i ≫ (v - d ≫ p) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, hd, sq, sub_self]
    obtain ⟨t, ht, hp⟩ := onto _ hz
    exact ⟨t + d, by simp [Preadditive.comp_add, ht, hd],
      by rw [Preadditive.add_comp, hp, sub_add_cancel]⟩

private theorem strong_iff_rigid : Strong i p ↔ Weak i p ∧ Rigid i p := by
  constructor
  · intro h
    refine ⟨fun u v sq => (h u v sq).exists, ?_⟩
    intro t hi hp
    exact (h 0 0 (by simp)).unique ⟨hi, hp⟩ (by simp)
  · rintro ⟨weak, rigid⟩ u v sq
    obtain ⟨d, hi, hp⟩ := weak u v sq
    refine ⟨d, ⟨hi, hp⟩, ?_⟩
    rintro t ⟨hti, htp⟩
    apply sub_eq_zero.mp
    exact rigid (t - d) (by rw [Preadditive.comp_sub, hti, hi, sub_self])
      (by rw [Preadditive.sub_comp, htp, hp, sub_self])
end

theorem OMA.solution : type_of% @OMA.S_mo_183054_c2.main := by
  intro D cat pre E M
  constructor
  · rintro ⟨both, strict⟩
    constructor
    · intro A B X Y e m he hm
      obtain ⟨f, r⟩ := both e m he hm
      obtain ⟨w, rigid⟩ := strong_iff_rigid.mp f
      obtain ⟨a, b⟩ := weak_iff_tests.mp w
      exact ⟨a, b, rigid, weak_iff_tests.mp r⟩
    · by_contra no
      apply strict
      intro A B X Y e m he hm
      refine strong_iff_rigid.mpr ⟨(both e m he hm).2, ?_⟩
      intro t ht hp
      by_contra hne
      exact no ⟨A, B, X, Y, e, m, he, hm, t, ht, hp, hne⟩
  · rintro ⟨tests, A, B, X, Y, e, m, he, hm, t, ht, hp, hne⟩
    constructor
    · intro A' B' X' Y' i p hi hq
      obtain ⟨a, b, c, r⟩ := tests i p hi hq
      exact ⟨strong_iff_rigid.mpr ⟨weak_iff_tests.mpr ⟨a, b⟩, c⟩, weak_iff_tests.mpr r⟩
    · intro h
      exact hne ((strong_iff_rigid.mp (h e m he hm)).2 t ht hp)
