import OMAStatements.S_mo_187699_c2

open OMA.S_mo_187699_c2

private def P (n s k : ℕ) : Set (List ℕ) :=
  {l | l.sum = s ∧ l.Pairwise (· ≥ ·) ∧ ∀ d ∈ l, 0 < d ∧ d ∣ n ∧ d ≤ k}

private theorem table (n s k : ℕ) :
    (P n s k).Finite ∧ (P n s k).ncard = count n s k := by
  match s, k with
  | 0, k =>
    have e : P n 0 k = {[]} := by
      ext l
      cases l with
      | nil => simp [P]
      | cons a l =>
        simp only [P, Set.mem_setOf_eq, List.sum_cons, Set.mem_singleton_iff,
          List.cons_ne_nil, iff_false]
        rintro ⟨h, _, ha⟩
        have := (ha a (by simp)).1
        omega
    rw [e, count]
    simp
  | s+1, 0 =>
    have e : P n (s+1) 0 = ∅ := by
      ext l
      simp only [P, Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      rintro ⟨h, _, ha⟩
      cases l with
      | nil => simp at h
      | cons a l =>
        obtain ⟨hp, _, hb⟩ := ha a (by simp)
        omega
    rw [e, count]
    simp
  | s+1, k+1 =>
    obtain ⟨fa, ca⟩ := table n (s+1) k
    have split : ∀ l ∈ P n (s+1) (k+1), l ∈ P n (s+1) k ∨
        ((k+1 ∣ n ∧ k ≤ s) ∧ l ∈ List.cons (k+1) '' P n (s-k) (k+1)) := by
      rintro l ⟨hs, ho, hd⟩
      cases l with
      | nil => simp at hs
      | cons a l =>
        rw [List.sum_cons] at hs
        rw [List.pairwise_cons] at ho
        obtain ⟨_, ha, hb⟩ := hd a (by simp)
        by_cases h : a = k+1
        · subst a
          exact Or.inr ⟨⟨ha, by omega⟩, l, ⟨by omega, ho.2,
            fun d h => hd d (List.mem_cons_of_mem _ h)⟩, rfl⟩
        · left
          refine ⟨by rw [List.sum_cons]; exact hs, List.pairwise_cons.mpr ho, ?_⟩
          intro d hmem
          obtain ⟨hp, hv, _⟩ := hd d hmem
          refine ⟨hp, hv, ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hm
          · omega
          · have := ho.1 d hm
            omega
    have sub : P n (s+1) k ⊆ P n (s+1) (k+1) := by
      rintro l ⟨hs, ho, hd⟩
      refine ⟨hs, ho, fun d hm => ?_⟩
      obtain ⟨hp, hv, hb⟩ := hd d hm
      exact ⟨hp, hv, by omega⟩
    rw [count]
    split_ifs with h
    · obtain ⟨fb, cb⟩ := table n (s-k) (k+1)
      have e : P n (s+1) (k+1) =
          P n (s+1) k ∪ List.cons (k+1) '' P n (s-k) (k+1) := by
        apply Set.Subset.antisymm
        · intro l hl
          exact (split l hl).imp_right And.right
        · apply Set.union_subset sub
          rintro _ ⟨l, ⟨hs, ho, hd⟩, rfl⟩
          refine ⟨by rw [List.sum_cons]; omega, List.pairwise_cons.mpr
            ⟨fun d hm => (hd d hm).2.2, ho⟩, ?_⟩
          intro d hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨by omega, h.1, le_rfl⟩
          · exact hd d hm
      have dis : Disjoint (P n (s+1) k) (List.cons (k+1) '' P n (s-k) (k+1)) := by
        rw [Set.disjoint_left]
        rintro _ hx ⟨l, _, rfl⟩
        have := (hx.2.2 (k+1) (by simp)).2.2
        omega
      rw [e]
      refine ⟨fa.union (fb.image _), ?_⟩
      rw [Set.ncard_union_eq dis fa (fb.image _), Set.ncard_image_of_injective,
        ca, cb]
      intro a b hab
      exact (List.cons.inj hab).2
    · have e : P n (s+1) (k+1) = P n (s+1) k :=
        Set.Subset.antisymm (fun l hl => (split l hl).resolve_right (fun x => h x.1)) sub
      rw [e, add_zero]
      exact ⟨fa, ca⟩
termination_by s + k
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_mo_187699_c2.main := by
  intro n hn
  have e : partitions n = P n n n := by
    ext l
    constructor
    · rintro ⟨hs, ho, hd⟩
      exact ⟨hs, ho, fun d hm => ⟨(hd d hm).1, (hd d hm).2,
        Nat.le_of_dvd hn (hd d hm).2⟩⟩
    · rintro ⟨hs, ho, hd⟩
      exact ⟨hs, ho, fun d hm => ⟨(hd d hm).1, (hd d hm).2.1⟩⟩
  rw [e]
  exact table n n n
