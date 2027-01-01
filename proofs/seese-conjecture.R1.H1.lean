import OMAReductions.R_seese_conjecture_R1

-- Credit: @charlesbreeze
-- Statement by @592pmp4wyd-dot. Reduction by @mcmorrod-web in
-- https://github.com/lefttosolve2/open-math-agents/pull/426110
-- Previous proof: https://github.com/lefttosolve2/open-math-agents/blob/b35444ba5aaa6da3bcc7ef860ed277f054179392/proofs/seese-conjecture.R1.H1.lean
-- Combines the two adjacency inductions in our earlier local draft.

open OMA.S_seese_conjecture

theorem OMA.solution : OMA.R_seese_conjecture_R1.H1 := by
  have edge {k : ℕ} (e : Expr k) (x y : VExpr e) :
      exprAdj e x y → x ≠ y ∧ exprAdj e y x := by
    induction e with
    | empty => exact Empty.elim x
    | single => exact False.elim
    | union a b ia ib =>
      cases x <;> cases y <;> intro h
      · obtain ⟨ne, rev⟩ := ia _ _ h
        exact ⟨fun e => ne (Sum.inl.inj e), rev⟩
      · exact False.elim h
      · exact False.elim h
      · obtain ⟨ne, rev⟩ := ib _ _ h
        exact ⟨fun e => ne (Sum.inr.inj e), rev⟩
    | relabel i j e ih => exact ih x y
    | addEdges i j e ih =>
      rintro (h | ⟨ne, hij, h⟩)
      · obtain ⟨ne, rev⟩ := ih x y h
        exact ⟨ne, Or.inl rev⟩
      · exact ⟨ne, Or.inr ⟨ne.symm, hij, h.symm.imp And.symm And.symm⟩⟩
  refine ⟨fun e x h => (edge e x x h).1 rfl, fun e x y h => (edge e x y h).2, ?_, ?_⟩
  · intro k G
    exact ⟨.empty, (Equiv.equivOfIsEmpty (Fin 0) Empty), fun u => Fin.elim0 u⟩
  · intro k hk G
    refine ⟨.single ⟨0,hk⟩, (Equiv.ofUnique (Fin 1) Unit), fun u v => ?_⟩
    change G.Adj u v ↔ False
    rw [Subsingleton.elim v u]
    exact iff_false_intro G.irrefl
