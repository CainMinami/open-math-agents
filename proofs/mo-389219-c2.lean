import OMAStatements.S_mo_389219_c2

open OMA.S_mo_389219_c2

theorem OMA.solution : type_of% @OMA.S_mo_389219_c2.main := by
  intro d F I hI n
  constructor
  · let g := pull F n
    constructor
    · intro h
      constructor
      · obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h.1
        have hc : I ≤ P.comap g := Ideal.map_le_iff_le_comap.mp hle
        refine ⟨P.comap g, hc, hI.2 _ hc (hp.isPrime.comap g), ?_⟩
        exact (Ideal.map_le_iff_le_comap.mpr le_rfl).trans_lt
          (lt_top_iff_ne_top.mpr hp.ne_top) |>.ne
      · intro M hm _
        by_cases e : M.map g = ⊤
        · exact Or.inl e
        exact Or.inr ⟨e, fun P hP => h.2 P ((Ideal.map_mono hm).trans hP)⟩
    · rintro ⟨⟨M, hm, _, hne⟩, hf⟩
      refine ⟨fun e => hne (top_unique (e ▸ (Ideal.map_mono (f := g) hm) :
        ⊤ ≤ M.map g)), ?_⟩
      intro P hP hp
      have hc : I ≤ P.comap g := Ideal.map_le_iff_le_comap.mp hP
      have hl : (P.comap g).map g ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
      rcases hf _ hc (hI.2 _ hc (hp.comap g)) with e | h
      · exact (hp.ne_top (top_unique (e ▸ hl))).elim
      exact h.2 P hl hp
  · intro hin hi
    induction n with
    | zero => simpa [pull] using hI
    | succ n ih =>
      rw [pull, ← Ideal.map_map]
      refine ⟨fun e => ih.1 ((Ideal.map_eq_top_iff _ hin hi).mp e), ?_⟩
      intro P hP hp
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' _ hi P
        (ih.2 _ (Ideal.map_le_iff_le_comap.mp hP) (hp.comap _))
