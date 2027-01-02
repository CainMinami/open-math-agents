import OMAStatements.S_mo_307576_c2

namespace OMA.S_mo_307576_c2
variable {m : ℕ} (S : Fin m → Finset ℕ)

private theorem keep_mem (a t : Finset (Fin m)) (xs : List (Finset (Fin m))) :
    t ∈ keep S a xs → t = a ∨ t ∈ xs := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    rw [keep]
    split
    · split <;> simp only [List.mem_cons] <;> tauto
    · simp only [List.mem_cons]
      tauto

private theorem keep_rep (a t : Finset (Fin m)) (xs : List (Finset (Fin m))) (h : t = a ∨ t ∈ xs) :
    ∃ u ∈ keep S a xs, u.biUnion S = t.biUnion S ∧ t.card ≤ u.card := by
  induction xs with
  | nil =>
    simp at h
    subst t
    exact ⟨a, by simp [keep], rfl, le_rfl⟩
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rw [keep]
    split
    · rename_i e
      split
      · rename_i c
        rcases h with rfl | rfl | h
        · exact ⟨_, List.mem_cons_self, rfl, le_rfl⟩
        · exact ⟨a, List.mem_cons_self, e, c⟩
        · exact ⟨t, List.mem_cons_of_mem _ h, rfl, le_rfl⟩
      · rename_i c
        rcases h with rfl | rfl | h
        · exact ⟨x, List.mem_cons_self, e.symm, le_of_not_ge c⟩
        · exact ⟨_, List.mem_cons_self, rfl, le_rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ h, rfl, le_rfl⟩
    · by_cases ht : t = x
      · subst t
        exact ⟨x, List.mem_cons_self, rfl, le_rfl⟩
      obtain ⟨u, hu, e, c⟩ := ih (by tauto)
      exact ⟨u, List.mem_cons_of_mem _ hu, e, c⟩

private theorem merge_mem (t : Finset (Fin m)) (xs : List (Finset (Fin m))) :
    t ∈ mergeRow S xs → t ∈ xs := by
  induction xs with
  | nil => simp [mergeRow]
  | cons a xs ih =>
    rw [mergeRow, List.mem_cons]
    exact fun h => (keep_mem S a t _ h).imp_right ih

private theorem merge_rep (t : Finset (Fin m)) (xs : List (Finset (Fin m))) (h : t ∈ xs) :
    ∃ u ∈ mergeRow S xs, u.biUnion S = t.biUnion S ∧ t.card ≤ u.card := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [mergeRow]
    rcases List.mem_cons.mp h with h | h
    · exact keep_rep S a t _ (.inl h)
    obtain ⟨v, hv, e, c⟩ := ih h
    obtain ⟨u, hu, f, d⟩ := keep_rep S a v _ (.inr hv)
    exact ⟨u, hu, f.trans e, c.trans d⟩

variable {b : ℕ}

private theorem sound (hb : 0 < b) (l : List (Fin m)) (t : Finset (Fin m))
    (h : t ∈ row S b l) :
    (∀ j ∈ t, j ∈ l) ∧ (t.biUnion S).card < b := by
  induction l generalizing t with
  | nil =>
    simp [row] at h
    subst t
    simp [hb]
  | cons i l ih =>
    rw [row] at h
    have hm := merge_mem S t _ h
    simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
    rcases hm with ht | ⟨⟨u, hu, rfl⟩, hc⟩
    · exact ⟨fun j hj => List.mem_cons_of_mem _ ((ih t ht).1 j hj), (ih t ht).2⟩
    refine ⟨?_, hc⟩
    intro j hj
    exact List.mem_cons.mpr ((Finset.mem_insert.mp hj).imp_right ((ih u hu).1 j))

private theorem complete (hb : 0 < b) (l : List (Fin m)) (hl : l.Nodup)
    (t : Finset (Fin m)) (hs : ∀ j ∈ t, j ∈ l) (hc : (t.biUnion S).card < b) :
    ∃ u ∈ row S b l, u.biUnion S = t.biUnion S ∧ t.card ≤ u.card := by
  induction l generalizing t with
  | nil =>
    have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      simpa using hs j hj
    subst t
    exact ⟨∅, by simp [row], rfl, le_rfl⟩
  | cons i l ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hl
    let r := row S b l
    let candidates := r ++ (r.map (fun a => insert i a)).filter
      (fun a => decide ((a.biUnion S).card < b))
    have step : ∃ v ∈ candidates, v.biUnion S = t.biUnion S ∧ t.card ≤ v.card := by
      by_cases hit : i ∈ t
      · have sub : ∀ j ∈ t.erase i, j ∈ l := by
          intro j hj
          obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
          exact (List.mem_cons.mp (hs j hj')).resolve_left hne
        have small := lt_of_le_of_lt (Finset.card_le_card
          (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.erase_subset i t))) hc
        obtain ⟨u, hu, e, c⟩ := ih hd _ sub small
        have fresh : i ∉ u := fun h => hi ((sound S hb l u hu).1 i h)
        have eq : (insert i u).biUnion S = t.biUnion S := by
          rw [Finset.biUnion_insert, e, ← Finset.biUnion_insert, Finset.insert_erase hit]
        refine ⟨insert i u, List.mem_append.mpr (.inr ?_), eq, ?_⟩
        · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u, hu, rfl⟩,
            decide_eq_true (show ((insert i u).biUnion S).card < b by rw [eq]; exact hc)⟩
        · rw [Finset.card_insert_of_notMem fresh]
          have H := Finset.card_erase_add_one hit
          omega
      · have sub : ∀ j ∈ t, j ∈ l := by
          intro j hj
          exact (List.mem_cons.mp (hs j hj)).resolve_left (fun e => hit (e ▸ hj))
        obtain ⟨u, hu, e, c⟩ := ih hd t sub hc
        exact ⟨u, List.mem_append.mpr (.inl hu), e, c⟩
    obtain ⟨v, hv, e, c⟩ := step
    obtain ⟨u, hu, f, d⟩ := merge_rep S v candidates hv
    rw [row]
    exact ⟨u, hu, f.trans e, c.trans d⟩

private theorem best (xs : List (Finset (Fin m))) :
    (largest xs = ∅ ∨ largest xs ∈ xs) ∧
    ∀ t ∈ xs, Finset.card t ≤ (largest xs).card := by
  induction xs with
  | nil => simp [largest]
  | cons a xs ih =>
    simp only [largest, List.mem_cons]
    split
    · rename_i c
      refine ⟨.inr (.inl rfl), ?_⟩
      rintro t (rfl | h)
      · exact le_rfl
      · exact (ih.2 t h).trans c
    · rename_i c
      refine ⟨ih.1.imp_right Or.inr, ?_⟩
      rintro t (rfl | h)
      · exact le_of_not_ge c
      · exact ih.2 t h

end OMA.S_mo_307576_c2

open OMA.S_mo_307576_c2

theorem OMA.solution : type_of% @OMA.S_mo_307576_c2.main := by
  intro m b S hb
  unfold solve
  have H := best (row S b (List.finRange m))
  constructor
  · rcases H.1 with e | h
    · rw [e]
      simp [hb]
    · exact (sound S hb _ _ h).2
  intro t ht
  obtain ⟨u, hu, _, c⟩ := complete S hb _ (List.nodup_finRange m) t
    (fun j _ => List.mem_finRange j) ht
  exact c.trans (H.2 u hu)
