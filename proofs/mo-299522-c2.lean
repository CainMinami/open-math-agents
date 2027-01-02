import OMAStatements.S_mo_299522_c2

open OMA.S_mo_299522_c2

private theorem covered {n : ℕ} {G : Graph n} (h : G ⊆ possibleEdges n) :
    G ∈ candidates n := by
  let L := ((List.finRange n).product (List.finRange n)).filter
    (fun e => decide (e.1 < e.2))
  apply List.mem_map.mpr
  refine ⟨L.filter (fun e => decide (e ∈ G)), List.mem_sublists.mpr
    (List.filter_sublist), ?_⟩
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun he => ⟨by
    have hh := h he
    rcases e with ⟨a,b⟩
    simp [L]
    simpa [possibleEdges] using hh, he⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_299522_c2.main := by
  intro n m T
  unfold construct
  constructor
  · intro G h
    have hs := List.find?_some h
    exact of_decide_eq_true hs
  · rw [List.find?_eq_none]
    simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_exists]
    exact ⟨fun h G hg => h G (covered hg.1) hg, fun h G _ => h G⟩
