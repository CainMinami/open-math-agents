import OMAStatements.S_mo_124337_c2

open OMA.S_mo_124337_c2

theorem OMA.solution : type_of% @OMA.S_mo_124337_c2.main := by
  intro A M _ _ _ _ _ _ _ q
  have mem (S : Finset M) : S ∈ candidates q ↔ good q S := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_univ, true_and, good]
  have spec (S : Finset M) :
      S ∈ largest q ↔ good q S ∧ ∀ T, good q T → T.card ≤ S.card := by
    rw [largest, Finset.mem_filter]
    constructor
    · rintro ⟨hs, he⟩
      refine ⟨(mem S).mp hs, fun T ht => ?_⟩
      rw [he]
      exact Finset.le_sup (f := Finset.card) ((mem T).mpr ht)
    · rintro ⟨hs, hmax⟩
      have h := (mem S).mpr hs
      exact ⟨h, le_antisymm (Finset.le_sup h)
        (Finset.sup_le fun T ht => hmax T ((mem T).mp ht))⟩
  refine ⟨?_, spec⟩
  have hn : (candidates q).Nonempty := ⟨∅, (mem ∅).mpr (by simp [good])⟩
  obtain ⟨S, hs, hmax⟩ := Finset.exists_max_image (candidates q) Finset.card hn
  exact ⟨S, (spec S).mpr ⟨(mem S).mp hs, fun T ht => hmax T ((mem T).mpr ht)⟩⟩
