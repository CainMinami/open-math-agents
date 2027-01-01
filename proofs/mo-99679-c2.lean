import OMAStatements.S_mo_99679_c2

theorem OMA.solution : type_of% @OMA.S_mo_99679_c2.main := by
  intro R M _ _ _ _ ι T _ _ f sep
  constructor
  · intro hfin s a h
    -- 每个尾段的公共核构成升链。
    let K : ℕ →o Submodule R M :=
      { toFun := fun k => ⨅ n ≥ k, LinearMap.ker (f (a n))
        monotone' := by
          intro i j hij
          exact le_iInf fun n => le_iInf fun hn =>
            iInf₂_le n (hij.trans hn) }
    have mem (k : ℕ) (x : M) : x ∈ K k ↔ ∀ n ≥ k, f (a n) x = 0 := by
      simp [K, Submodule.mem_iInf, LinearMap.mem_ker]
    have hnoeth : IsNoetherian R M := inferInstance
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth K
    refine ⟨N, fun n hn x hx => (mem N x).mp ?_ n hn⟩
    obtain ⟨k, hk⟩ := h x hx
    rw [hN (max N k) (le_max_left _ _)]
    exact K.monotone (le_max_right N k) ((mem k x).mpr hk)
  · intro uniform
    suffices h : IsNoetherian R M from ⟨h.noetherian ⊤⟩
    apply monotone_stabilizes_iff_noetherian.mp
    intro C
    let s : Set M := {x | ∃ k, x ∈ C k}
    by_cases hs : ∃ k, s ⊆ (C k : Set M)
    · obtain ⟨k, hk⟩ := hs
      exact ⟨k, fun m hm => le_antisymm (C.monotone hm)
        (fun x hx => hk (show x ∈ s from ⟨m, hx⟩))⟩
    -- 若没有一项包含整个并集，逐项分离得到违反一致性的序列。
    have bad (k : ℕ) : ∃ i, C k ≤ LinearMap.ker (f i) ∧
        ∃ x ∈ s, f i x ≠ 0 := by
      obtain ⟨x, hx, hxk⟩ := Set.not_subset.mp (fun h => hs ⟨k, h⟩ :
        ¬ s ⊆ (C k : Set M))
      obtain ⟨i, hi, hix⟩ := sep (C k) x hxk
      exact ⟨i, hi, x, hx, hix⟩
    choose a ha using bad
    have pointwise : ∀ x ∈ s, ∃ k, ∀ n ≥ k, f (a n) x = 0 := by
      rintro x ⟨k, hk⟩
      exact ⟨k, fun n hn => LinearMap.mem_ker.mp ((ha n).1 (C.monotone hn hk))⟩
    obtain ⟨N, hN⟩ := uniform s a pointwise
    obtain ⟨x, hx, hne⟩ := (ha N).2
    exact (hne (hN N le_rfl x hx)).elim
