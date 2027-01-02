import OMAStatements.S_mo_384171_c2

open Polynomial Set

theorem OMA.solution : type_of% @OMA.S_mo_384171_c2.main := by
  classical
  intro a b f _ hf hn _
  constructor
  · intro h
    let p : Polynomial ℝ := ∏ z ∈ h.toFinset, (X - C z)
    have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => (monic_X_sub_C z).ne_zero
    have hz : ∀ x ∈ Icc a b, f x = 0 → p.eval x = 0 := by
      intro x hx he
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero (h.mem_toFinset.mpr ⟨hx, he⟩) (by simp)
    refine ⟨p, hp, ?_⟩
    intro ε hε
    let s := Icc a b ∩ {x : ℝ | ε ≤ |p.eval x|}
    have hs : IsCompact s :=
      isCompact_Icc.inter_right (isClosed_le continuous_const p.continuous.abs)
    by_cases hne : s.Nonempty
    · obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn hne (hf.continuousOn.mono inter_subset_left)
      have hpos : 0 < f y := by
        refine lt_of_le_of_ne (hn y hy.1) ?_
        intro he
        have hh : ε ≤ |p.eval y| := hy.2
        rw [hz y hy.1 he.symm, abs_zero] at hh
        exact hε.not_ge hh
      refine ⟨f y, hpos, ?_⟩
      intro x hx hlt
      exact lt_of_not_ge fun hge => hlt.not_ge (hmin (show x ∈ s from ⟨hx, hge⟩))
    · exact ⟨1, one_pos, fun x hx _ => lt_of_not_ge fun hge => hne ⟨x, hx, hge⟩⟩
  · rintro ⟨p, hp, h⟩
    refine (p.roots.toFinset.finite_toSet).subset ?_
    rintro x ⟨hx, he⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    change p.eval x = 0
    by_contra hne
    obtain ⟨δ, hd, hδ⟩ := h _ (abs_pos.mpr hne)
    exact (lt_irrefl _) (hδ x hx (by rw [he]; exact hd))
