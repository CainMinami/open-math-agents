import OMAStatements.S_mo_39936_c2

open CategoryTheory AlgebraicGeometry OMA.S_mo_39936_c2

theorem OMA.solution : type_of% @OMA.S_mo_39936_c2.main := by
  intro S P E r _ π B
  have iffId (a : LineQuot E π) : Tautological B a ↔ B.classify a = 𝟙 P := by
    constructor
    · intro ha
      obtain ⟨b, hb, he⟩ := B.natural a (𝟙 P) (Category.id_comp π)
      rw [Category.id_comp] at he
      exact he.symm.trans ((ha _ _ b).mpr hb)
    · intro ha T g f h b
      obtain ⟨c, ⟨e, he⟩, hc⟩ := B.natural a g h
      rw [ha, Category.comp_id] at hc
      constructor
      · intro hb
        obtain ⟨i, hi⟩ := (B.fibers c b).mp (hc.trans hb.symm)
        refine ⟨e ≪≫ i, ?_⟩
        simp only [Iso.trans_hom, ← Category.assoc, he]
        rw [Category.assoc, hi]
      · rintro ⟨i, hi⟩
        refine Eq.trans ((B.fibers b c).mpr ⟨i.symm ≪≫ e, ?_⟩) hc
        rw [← cancel_epi ((AlgebraicGeometry.Scheme.Modules.pullbackComp g π ≪≫
          AlgebraicGeometry.Scheme.Modules.pullbackCongr h).hom.app E), ← Category.assoc, ← hi]
        simp [he]
  refine ⟨?_, iffId, ?_⟩
  · obtain ⟨a, ha⟩ := B.onto (𝟙 P) (Category.id_comp π)
    exact ⟨a, (iffId a).mpr ha⟩
  · intro a b ha hb
    obtain ⟨e, he⟩ := (B.fibers a b).mp (((iffId a).mp ha).trans ((iffId b).mp hb).symm)
    have := a.surj
    exact ⟨e, he, fun i hi => Iso.ext ((cancel_epi a.q).mp (hi.trans he.symm))⟩
