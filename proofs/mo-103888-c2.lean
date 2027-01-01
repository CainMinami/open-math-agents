import OMAStatements.S_mo_103888_c2

open OMA.S_mo_103888_c2

private theorem initial : balanced Prod.fst := by
  intro g
  have h : (Finset.univ.filter fun i : PointId => i.1 = g) =
      ({g} : Finset GroupId) ×ˢ (Finset.univ : Finset (Fin 100)) := by
    ext i
    cases i
    simp [eq_comm]
  rw [h]
  simp

private theorem complete (b : Assignment) : b ∈ enumerate points := by
  have aux (xs : List PointId) : ∃ a ∈ enumerate xs, ∀ i ∈ xs, a i = b i := by
    induction xs with
    | nil => exact ⟨Prod.fst, by simp [enumerate], by simp⟩
    | cons i xs ih =>
      obtain ⟨a, ha, he⟩ := ih
      refine ⟨Function.update a i (b i), ?_, ?_⟩
      · rw [enumerate]
        exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b i, by simp, rfl⟩⟩
      · intro j hj
        by_cases h : j = i
        · simp [h]
        · rw [Function.update_of_ne h]
          exact he j ((List.mem_cons.mp hj).resolve_left h)
  obtain ⟨a, ha, he⟩ := aux points
  have eq : a = b := by
    funext i
    apply he
    exact List.mem_flatMap.mpr ⟨i.1, by simp, List.mem_map.mpr ⟨i.2, by simp, rfl⟩⟩
  exact eq ▸ ha

theorem OMA.solution : type_of% @OMA.S_mo_103888_c2.main := by
  intro w cost _
  let le : Assignment → Assignment → Bool := fun a b => decide (cost a ≤ cost b)
  have cmp (a b : Assignment) : le a b = true ↔ cost a ≤ cost b := decide_eq_true_iff
  have scan (xs : List Assignment) (a : Assignment) (ha : balanced a) :
      balanced (xs.foldl (step le) a) ∧
      cost (xs.foldl (step le) a) ≤ cost a ∧
      ∀ b ∈ xs, balanced b → cost (xs.foldl (step le) a) ≤ cost b := by
    induction xs generalizing a with
    | nil => simp [ha]
    | cons b xs ih =>
      have next : balanced (step le a b) ∧ cost (step le a b) ≤ cost a ∧
          (balanced b → cost (step le a b) ≤ cost b) := by
        by_cases hb : balanced b
        · by_cases hc : cost b ≤ cost a
          · simp [step, hb, cmp, hc]
          · simp [step, hb, cmp, hc, ha, le_of_not_ge hc]
        · simp [step, hb, ha]
      obtain ⟨h, hle, hall⟩ := ih _ next.1
      rw [List.foldl_cons]
      refine ⟨h, hle.trans next.2.1, ?_⟩
      intro c hc hbal
      rcases List.mem_cons.mp hc with rfl | hm
      · exact hle.trans (next.2.2 hbal)
      · exact hall c hm hbal
  obtain ⟨h, _, hall⟩ := scan (enumerate points) _ initial
  exact ⟨h, fun b hb => hall b (complete b) hb⟩
