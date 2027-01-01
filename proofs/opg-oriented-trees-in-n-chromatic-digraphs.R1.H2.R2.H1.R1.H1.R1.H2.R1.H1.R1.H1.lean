import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Outward stars from a chromatic lower bound

Counting each nonloop arc at both ends gives a vertex with indegree at most
its outdegree in every nonempty induced subgraph. If all outdegrees are below
`n`, we can remove such a vertex and color it last with one of `2 * n - 1` colors.
-/

open SimpleGraph

section

open Classical

variable {V : Type}

private def properArc (D : Digraph V) (x y : V) : Prop := y ≠ x ∧ D.Adj x y

private theorem balancedVertex (D : Digraph V) (A : Finset V) (hA : A.Nonempty) :
    ∃ v ∈ A, (A.bipartiteBelow (properArc D) v).card ≤
      (A.bipartiteAbove (properArc D) v).card := by
  by_contra! h
  have count := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := A) (t := A) (properArc D)
  refine (ne_of_lt ?_) count
  exact Finset.sum_lt_sum_of_nonempty hA h

private theorem greedyColor (D : Digraph V) {n : ℕ} (hn : 1 ≤ n) (A : Finset V)
    (small : ∀ x ∈ A, (A.bipartiteAbove (properArc D) x).card < n) :
    ∃ c : V → Fin (2 * n - 1), ∀ x ∈ A, ∀ y ∈ A,
      (fromRel D.Adj).Adj x y → c x ≠ c y := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst A
      exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    obtain ⟨v, hv, balance⟩ := balancedVertex D A hA
    have smaller : ∀ x ∈ A.erase v, ((A.erase v).bipartiteAbove (properArc D) x).card < n := by
      intro x hx
      apply lt_of_le_of_lt _ (small x (Finset.mem_of_mem_erase hx))
      exact Finset.card_le_card (Finset.filter_subset_filter (properArc D x)
        (Finset.erase_subset v A))
    obtain ⟨c, hc⟩ := ih (A.erase v) (Finset.erase_ssubset hv) smaller
    let N := A.bipartiteAbove (properArc D) v ∪ A.bipartiteBelow (properArc D) v
    have few : (N.image c).card < (Finset.univ : Finset (Fin (2 * n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      apply lt_of_le_of_lt Finset.card_image_le
      have bound : N.card ≤ (A.bipartiteAbove (properArc D) v).card +
          (A.bipartiteBelow (properArc D) v).card := Finset.card_union_le _ _
      have out := small v hv
      omega
    obtain ⟨col, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card few
    have avoid (y : V) (hy : y ∈ A) (e : (fromRel D.Adj).Adj v y) : col ≠ c y := by
      intro eq
      apply fresh
      rw [eq]
      apply Finset.mem_image_of_mem
      apply Finset.mem_union.mpr
      obtain ⟨ne, dir⟩ := (fromRel_adj D.Adj v y).mp e
      rcases dir with h | h
      · exact Or.inl ((Finset.mem_bipartiteAbove (properArc D)).mpr ⟨hy, ne.symm, h⟩)
      · exact Or.inr ((Finset.mem_bipartiteBelow (properArc D)).mpr ⟨hy, ne, h⟩)
    refine ⟨fun x => if x = v then col else c x, ?_⟩
    intro x hx y hy e
    by_cases h : x = v
    · subst x
      simp only [if_neg e.ne.symm]
      exact avoid y hy e
    by_cases k : y = v
    · subst y
      simp only [if_neg h]
      exact (avoid x hx e.symm).symm
    simp only [if_neg h, if_neg k]
    exact hc x (Finset.mem_erase.mpr ⟨h, hx⟩) y (Finset.mem_erase.mpr ⟨k, hy⟩) e

end

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n hn V _ D S high
  by_contra noStar
  have small : ∀ x ∈ S.toFinset, (S.toFinset.bipartiteAbove (properArc D) x).card < n := by
    intro x hx
    by_contra! big
    have size : Fintype.card (Fin n) ≤ (S.toFinset.bipartiteAbove (properArc D) x).card := by
      simpa only [Fintype.card_fin] using big
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset size
    apply noStar
    refine ⟨x, Set.mem_toFinset.mp hx, e, ?_⟩
    intro i
    have hi : e i ∈ S.toFinset.bipartiteAbove (properArc D) x := he ⟨i, rfl⟩
    obtain ⟨hy, arc⟩ := (Finset.mem_bipartiteAbove (properArc D)).mp hi
    exact ⟨Set.mem_toFinset.mp hy, arc⟩
  obtain ⟨c, hc⟩ := greedyColor D hn S.toFinset small
  have col : ((fromRel D.Adj).induce S).Colorable (2 * n - 1) := by
    refine ⟨Coloring.mk (fun x => c x.val) ?_⟩
    intro x y e
    exact hc x.val (Set.mem_toFinset.mpr x.property) y.val (Set.mem_toFinset.mpr y.property) e
  have lower := le_chromaticNumber_iff_colorable.mp high (2 * n - 1) col
  omega
