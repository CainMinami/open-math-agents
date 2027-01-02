import OMAStatements.S_mo_321982_c2

open OMA.S_mo_321982_c2
open Set

theorem OMA.solution : type_of% @OMA.S_mo_321982_c2.main := by
  classical
  intro A hinf had
  letI := psiTop A
  let N (a : A) (S : Set ℕ) : Set (ℕ ⊕ A) :=
    {x | x = Sum.inr a ∨ x ∈ Sum.inl '' S}
  have hopen (a : A) (S : Set ℕ) (hS : (a.val \ S).Finite) : IsOpen (N a S) := by
    change ∀ b : A, Sum.inr b ∈ N a S → _
    intro b hb
    have hba : b = a := by simpa [N] using hb
    subst b
    exact hS.subset (by
      rintro n ⟨hn, hnot⟩
      exact ⟨hn, fun hs => hnot (Or.inr ⟨n, hs, rfl⟩)⟩)
  have hsingle (n : ℕ) : IsOpen ({Sum.inl n} : Set (ℕ ⊕ A)) := by
    change ∀ a : A, Sum.inr a ∈ ({Sum.inl n} : Set (ℕ ⊕ A)) → _
    intro a h
    simp at h
  have hfull (a : A) : IsOpen (N a a.val) := hopen a a.val (by simp)
  have hsep (n : ℕ) (a : A) : Disjoint ({Sum.inl n} : Set (ℕ ⊕ A)) (N a (a.val \ {n})) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have he : x = Sum.inl n := by simpa using hx
    subst x
    rcases hy with h | ⟨k, hk, he⟩
    · simp at h
    · have hkn : k = n := Sum.inl.inj he
      subst k
      exact hk.2 (by simp)
  have hcut (n : ℕ) (a : A) : IsOpen (N a (a.val \ {n})) :=
    hopen a _ ((Set.finite_singleton n).subset (by
      intro k hk
      by_contra h
      exact hk.2 ⟨hk.1, h⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    intro x y hxy
    cases x with
    | inl n =>
      cases y with
      | inl m =>
        refine ⟨{Sum.inl n}, {Sum.inl m}, hsingle n, hsingle m, by simp, by simp, ?_⟩
        exact Set.disjoint_singleton.mpr hxy
      | inr a =>
        exact ⟨_, _, hsingle n, hcut n a, by simp, Or.inl rfl, hsep n a⟩
    | inr a =>
      cases y with
      | inl n =>
        exact ⟨_, _, hcut n a, hsingle n, Or.inl rfl, by simp, (hsep n a).symm⟩
      | inr b =>
        have hab : a.val ≠ b.val := fun h => hxy (congrArg Sum.inr (Subtype.ext h))
        have ha : (a.val \ (a.val \ b.val)).Finite :=
          (had a.val a.property b.val b.property hab).subset (by
            intro n hn
            exact ⟨hn.1, by_contra (fun h => hn.2 ⟨hn.1, h⟩)⟩)
        refine ⟨_, _, hopen a _ ha, hfull b, Or.inl rfl, Or.inl rfl, ?_⟩
        apply Set.disjoint_left.mpr
        intro x hx hy
        rcases hx with h | ⟨n, hn, rfl⟩
        · subst x
          have he : a = b := by simpa [N] using hy
          exact hab (congrArg Subtype.val he)
        · rcases hy with h | ⟨m, hm, he⟩
          · simp at h
          · have hmn : m = n := Sum.inl.inj he
            subst m
            exact hn.2 hm
  · intro x
    cases x with
    | inl n => exact subset_closure ⟨n, rfl⟩
    | inr a =>
      apply mem_closure_iff.mpr
      intro U hU ha
      change ∀ b : A, Sum.inr b ∈ U → _ at hU
      have hf := hU a ha
      by_contra h
      apply (hinf a.val a.property) (hf.subset _)
      intro n hn
      exact ⟨hn, fun hU' => h ⟨Sum.inl n, hU', ⟨n, rfl⟩⟩⟩
  · rw [← isOpen_compl_iff]
    change ∀ a : A, Sum.inr a ∈ (range (Sum.inr : A → ℕ ⊕ A))ᶜ → _
    intro a h
    exact (h ⟨a, rfl⟩).elim
  · apply discreteTopology_iff_isOpen_singleton.mpr
    rintro ⟨x, a, rfl⟩
    let f : ↥(range (Sum.inr : A → ℕ ⊕ A)) → ℕ ⊕ A := Subtype.val
    have he : f ⁻¹' N a a.val = {⟨Sum.inr a, ⟨a, rfl⟩⟩} := by
      ext ⟨y, b, rfl⟩
      simp [f, N, Subtype.ext_iff]
    rw [← he]
    exact (hfull a).preimage continuous_subtype_val
