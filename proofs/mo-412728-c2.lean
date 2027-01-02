import OMAStatements.S_mo_412728_c2

namespace OMA.S_mo_412728_c2

variable {m n : ℕ}

private theorem best_spec (xs : List (Finset (Fin m))) :
    (∀ t, best xs = some t → t ∈ xs) ∧
    ∀ s ∈ xs, ∃ t, best xs = some t ∧ t.card ≤ s.card := by
  induction xs with
  | nil => simp [best]
  | cons a xs ih =>
    obtain ⟨sound, opt⟩ := ih
    rw [best]
    cases h : best xs with
    | none =>
      simp [h] at opt
      simp [opt]
    | some b =>
      have hb := sound b h
      simp [h] at opt
      simp only [List.mem_cons, Option.some.injEq]
      split <;> constructor
      · rintro t rfl
        exact Or.inl rfl
      · rintro s (rfl | hs)
        · exact ⟨_, rfl, le_rfl⟩
        · exact ⟨_, rfl, le_trans (by assumption) (opt s hs)⟩
      · rintro t rfl
        exact Or.inr hb
      · rintro s (rfl | hs)
        · exact ⟨_, rfl, by omega⟩
        · exact ⟨_, rfl, opt s hs⟩

private def Covers (A : Matrix (Fin m) (Fin n) Bool) (js : List (Fin n))
    (s : Finset (Fin m)) := ∀ j ∈ js, ∃ i ∈ s, A i j = true

private theorem search_spec (A : Matrix (Fin m) (Fin n) Bool)
    (k : ℕ) (cols : List (Fin n)) (hlen : cols.length ≤ k) :
    (∀ t, search A k cols = some t → Covers A cols t) ∧
    ∀ s, Covers A cols s → ∃ t, search A k cols = some t ∧ t.card ≤ s.card := by
  induction k generalizing cols with
  | zero =>
    cases cols <;> simp_all [search, Covers]
  | succ k ih =>
    cases cols with
    | nil => simp [search, Covers]
    | cons j js =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      have recSpec := fun i : Fin m => ih (js.filter fun l => !(A i l))
        (le_trans (List.length_filter_le _ _) hlen)
      rw [search]
      generalize hx : List.filterMap _ _ = xs
      constructor
      · intro t ht
        have hm := (best_spec xs).1 t ht
        rw [← hx, List.mem_filterMap] at hm
        obtain ⟨i, hi, he⟩ := hm
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp he
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ⟨i, Finset.mem_insert_self _ _, (List.mem_filter.mp hi).2⟩
        by_cases hit : A i l = true
        · exact ⟨i, Finset.mem_insert_self _ _, hit⟩
        obtain ⟨r, hr, hrl⟩ := (recSpec i).1 u hu l (by simp [hl, hit])
        exact ⟨r, Finset.mem_insert_of_mem hr, hrl⟩
      · intro s hs
        obtain ⟨i, hi, hit⟩ := hs j (by simp)
        have cov : Covers A (js.filter fun l => !(A i l)) (s.erase i) := by
          intro l hl
          obtain ⟨hl, miss⟩ := List.mem_filter.mp hl
          obtain ⟨r, hr, hrl⟩ := hs l (by simp [hl])
          refine ⟨r, Finset.mem_erase.mpr ⟨?_, hr⟩, hrl⟩
          rintro rfl
          simp [hrl] at miss
        obtain ⟨u, hu, bound⟩ := (recSpec i).2 _ cov
        have mem : insert i u ∈ xs := by
          rw [← hx, List.mem_filterMap]
          exact ⟨i, by simp [hit], by simp [hu]⟩
        obtain ⟨t, ht, hcard⟩ := (best_spec xs).2 _ mem
        refine ⟨t, ht, hcard.trans ?_⟩
        have := Finset.card_insert_le i u
        have := Finset.card_erase_add_one hi
        omega

end OMA.S_mo_412728_c2

open OMA.S_mo_412728_c2

theorem OMA.solution : type_of% @OMA.S_mo_412728_c2.main := by
  intro m n A _ _ _
  have equiv (s : Finset (Fin m)) :
      (∀ j, 0 < ∑ i ∈ s, (A i j).toNat) ↔ Covers A (List.finRange n) s := by
    simp [Covers, Nat.pos_iff_ne_zero, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)]
  obtain ⟨sound, opt⟩ := search_spec A n (List.finRange n) (by simp)
  unfold minimumCover
  cases h : search A n (List.finRange n) with
  | none =>
    rintro ⟨s, hs⟩
    obtain ⟨t, ht, _⟩ := opt s ((equiv s).mp hs)
    simp [h] at ht
  | some t =>
    refine ⟨(equiv t).mpr (sound t h), fun s hs => ?_⟩
    obtain ⟨u, hu, bound⟩ := opt s ((equiv s).mp hs)
    rw [h, Option.some.injEq] at hu
    exact hu.symm ▸ bound
