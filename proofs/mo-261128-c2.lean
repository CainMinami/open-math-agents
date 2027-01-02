import OMAStatements.S_mo_261128_c2

open OMA.S_mo_261128_c2

private theorem complete {d k : ℕ} (f : Fin k → Fin d) : f ∈ tuples d k := by
  induction k with
  | zero =>
    have e : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [tuples, e]
  | succ k ih =>
    rw [tuples, List.mem_flatMap]
    refine ⟨f 0, by simp, List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

private theorem optimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (xs : List (Pick m n)) :
    valid A (search A xs) ∧ ∀ p ∈ xs, valid A p → p.1 ≤ (search A xs).1 := by
  induction xs using List.reverseRecOn with
  | nil =>
    constructor
    · simp [search, valid, triangular]
    · simp
  | append_singleton xs p ih =>
    simp only [search, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    split
    · rename_i h
      refine ⟨h.2, fun q hq hv => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact (ih.2 q hq hv).trans h.1.le
      · simp [List.mem_singleton.mp hq]
    · rename_i h
      refine ⟨ih.1, fun q hq hv => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact ih.2 q hq hv
      · obtain rfl := List.mem_singleton.mp hq
        exact le_of_not_gt fun ht => h ⟨ht, hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_261128_c2.main := by
  intro m n A
  obtain ⟨hv, hb⟩ := optimal A (candidates m n)
  refine ⟨hv, ?_⟩
  rintro ⟨k, r, c⟩ h
  refine hb _ ?_ h
  have hr : k ≤ m := by simpa using Fintype.card_le_of_injective r (fun {_ _} => h.1 _ _)
  have hc : k ≤ n := by simpa using Fintype.card_le_of_injective c (fun {_ _} => h.2.1 _ _)
  exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le (le_min hr hc)),
    List.mem_flatMap.mpr ⟨r, complete r, List.mem_map.mpr ⟨c, complete c, rfl⟩⟩⟩
