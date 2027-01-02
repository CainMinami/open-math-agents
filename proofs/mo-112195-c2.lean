import OMAStatements.S_mo_112195_c2

-- Problem: mo-112195-c2
-- Upstream: open-math-agents statements/mo-112195-c2.lean (declaration OMA.S_mo_112195_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof:
By structural induction on a duplicate-free list `words`, `best words m` is the greatest cardinality
of a subset `W ⊆ words` whose total letter costs are bounded pointwise by `m`. At each cons step
`w :: ws` (with `w ∉ ws`), subsets not containing `w` are bounded by `best ws m`, while subsets
containing `w` require `∀ a, cost w a ≤ m a` and have `W.erase w` bounded by
`best ws (fun a => m a - cost w a)`. Applying this to a list enumerating all words completes the proof.
-/

namespace OMA.P1

open OMA.S_mo_112195_c2

private lemma best_spec {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (words : List (Fin L → α)) (hnodup : words.Nodup) :
    ∀ m : α → ℕ,
      IsGreatest {k : ℕ | ∃ W : Finset (Fin L → α), (∀ w ∈ W, w ∈ words) ∧ W.card = k ∧
        ∀ a, ∑ w ∈ W, cost w a ≤ m a} (best words m) := by
  induction words with
  | nil =>
    intro m
    refine ⟨⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp [best], fun a => by simp⟩, ?_⟩
    rintro k ⟨W, hsub, rfl, _⟩
    have hW : W = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have := hsub w hw
      simp at this
    simp [hW, best]
  | cons w ws ih =>
    intro m
    rw [List.nodup_cons] at hnodup
    obtain ⟨hw_not_in, hws_nodup⟩ := hnodup
    have ih_m := ih hws_nodup m
    have ih_sub := ih hws_nodup (fun a => m a - cost w a)
    by_cases hfit : ∀ a, cost w a ≤ m a
    · simp only [best, if_pos hfit]
      constructor
      · rcases le_total (best ws m) (best ws (fun a => m a - cost w a) + 1) with hle | hle
        · rw [max_eq_right hle]
          obtain ⟨W', hW'_sub, hW'_card, hW'_cost⟩ := ih_sub.1
          have hw_notin_W' : w ∉ W' := fun hw => hw_not_in (hW'_sub w hw)
          refine ⟨insert w W', ?_, ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem w (hW'_sub u hu')
          · rw [Finset.card_insert_of_notMem hw_notin_W', hW'_card]
          · intro a
            rw [Finset.sum_insert hw_notin_W']
            have h1 := hW'_cost a
            have h2 := hfit a
            omega
        · rw [max_eq_left hle]
          obtain ⟨W', hW'_sub, hW'_card, hW'_cost⟩ := ih_m.1
          exact ⟨W', fun u hu => List.mem_cons_of_mem w (hW'_sub u hu), hW'_card, hW'_cost⟩
      · rintro k ⟨W, hW_sub, rfl, hW_cost⟩
        by_cases hwW : w ∈ W
        · have hsub_erase : ∀ u ∈ W.erase w, u ∈ ws := by
            intro u hu
            have ⟨hne, huW⟩ := Finset.mem_erase.mp hu
            rcases List.mem_cons.mp (hW_sub u huW) with rfl | hus
            · exact absurd rfl hne
            · exact hus
          have hcost_erase : ∀ a, ∑ u ∈ W.erase w, cost u a ≤ m a - cost w a := by
            intro a
            have h1 := hW_cost a
            rw [← Finset.add_sum_erase W (fun u => cost u a) hwW] at h1
            omega
          have hle_sub : (W.erase w).card ≤ best ws (fun a => m a - cost w a) :=
            ih_sub.2 ⟨W.erase w, hsub_erase, rfl, hcost_erase⟩
          have hcard : W.card = (W.erase w).card + 1 := (Finset.card_erase_add_one hwW).symm
          rw [hcard]
          exact le_trans (Nat.add_le_add_right hle_sub 1) (le_max_right _ _)
        · have hsub_ws : ∀ u ∈ W, u ∈ ws := by
            intro u hu
            rcases List.mem_cons.mp (hW_sub u hu) with rfl | hus
            · exact absurd hu hwW
            · exact hus
          have hle_m : W.card ≤ best ws m := ih_m.2 ⟨W, hsub_ws, rfl, hW_cost⟩
          exact le_trans hle_m (le_max_left _ _)
    · simp only [best, if_neg hfit]
      constructor
      · obtain ⟨W', hW'_sub, hW'_card, hW'_cost⟩ := ih_m.1
        exact ⟨W', fun u hu => List.mem_cons_of_mem w (hW'_sub u hu), hW'_card, hW'_cost⟩
      · rintro k ⟨W, hW_sub, rfl, hW_cost⟩
        have hw_notin : w ∉ W := by
          intro hwW
          apply hfit
          intro a
          have h1 := hW_cost a
          have h2 : cost w a ≤ ∑ u ∈ W, cost u a :=
            Finset.single_le_sum (fun u _ => Nat.zero_le (cost u a)) hwW
          omega
        have hsub_ws : ∀ u ∈ W, u ∈ ws := by
          intro u hu
          rcases List.mem_cons.mp (hW_sub u hu) with rfl | hus
          · exact absurd hu hw_notin
          · exact hus
        exact ih_m.2 ⟨W, hsub_ws, rfl, hW_cost⟩

theorem sol_aux : ∀ (α : Type) [Fintype α] [DecidableEq α] (L : ℕ)
    (m : α → ℕ) (words : List (Fin L → α)), words.Nodup →
    (∀ w, w ∈ words) →
    IsGreatest {k : ℕ | ∃ W : Finset (Fin L → α), W.card = k ∧
      ∀ a, ∑ w ∈ W, cost w a ≤ m a} (best words m) := by
  intro α _ _ L m words hnodup hmem
  have h := best_spec words hnodup m
  convert h using 1
  ext k
  constructor
  · rintro ⟨W, hcard, hcost⟩
    exact ⟨W, fun w _ => hmem w, hcard, hcost⟩
  · rintro ⟨W, _, hcard, hcost⟩
    exact ⟨W, hcard, hcost⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_112195_c2.main := OMA.P1.sol_aux
