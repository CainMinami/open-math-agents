import OMAStatements.S_mo_173033_c2

open OMA.S_mo_173033_c2

private theorem min_spec {α : Type} (s : Finset α) (w : α → ℕ) (r : ℕ) :
    (s.inf fun a => (w a : WithTop ℕ)) ≤ ↑r ↔ ∃ a ∈ s, w a ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.inf_insert, inf_le_iff, ih]

theorem OMA.solution : type_of% @OMA.S_mo_173033_c2.main := by
  intro n k G inst
  have count : Fintype.card (Fin k → Fin n) = n ^ k := by simp
  refine ⟨?_, count, count ▸ Finset.card_le_univ _, ?_⟩
  · intro H h p f hf
    obtain ⟨e, he, hi⟩ := p f hf
    exact ⟨e, SimpleGraph.edgeSet_mono h he, hi⟩
  intro r
  let cost := fun f : Fin k → Fin n => G.edgeFinset.filter (inside f)
  have mem (f : Fin k → Fin n) : f ∈ candidates n k ↔ Function.Injective f := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    have eq : (Finset.univ : Finset (Fin k)).card = k := by simp
    conv => lhs; rhs; rw [← eq]
    rw [Finset.card_image_iff]
    simp
  have spec (w : Finset (Sym2 (Fin n)) → ℕ) (hw : Monotone w) :
      ((candidates n k).inf fun f => (w (cost f) : WithTop ℕ)) ≤ ↑r ↔
      ∃ S : Finset (Sym2 (Fin n)), S ⊆ G.edgeFinset ∧
        ¬ smallAlpha k (G.deleteEdges S) ∧ w S ≤ r := by
    rw [min_spec]
    constructor
    · rintro ⟨f, hf, hr⟩
      refine ⟨cost f, Finset.filter_subset _ _, ?_, hr⟩
      intro p
      obtain ⟨e, he, hi⟩ := p f ((mem f).mp hf)
      rw [SimpleGraph.edgeSet_deleteEdges] at he
      exact he.2 (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he.1, hi⟩)
    · rintro ⟨S, _, hp, hr⟩
      unfold smallAlpha at hp
      push Not at hp
      obtain ⟨f, hf, h⟩ := hp
      refine ⟨f, (mem f).mpr hf, le_trans (hw ?_) hr⟩
      intro e he
      obtain ⟨hg, hi⟩ := Finset.mem_filter.mp he
      by_contra hn
      apply h e _ hi
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨G.mem_edgeFinset.mp hg, hn⟩
  have hm : Monotone (load (n := n)) := by
    intro S T h
    exact Finset.sup_mono_fun fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ h)
  refine ⟨spec Finset.card (fun _ _ h => Finset.card_le_card h), ?_⟩
  simpa only [compute, cost, load, Finset.sup_le_iff, Finset.mem_univ, true_implies] using spec load hm
