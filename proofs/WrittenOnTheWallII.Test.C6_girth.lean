import FormalConjectures.WrittenOnTheWallII.Test

-- Credit: @science-prince (shorter proof)

open SimpleGraph

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_girth := by
  have h := @cycleGraph.isCycle_cycle 3
  obtain ⟨a, p, q, e⟩ := exists_girth_eq_length.2 (· _ h)
  exact eq_of_le_of_not_lt (by simpa using girth_le_length h) λ l =>
    q.1.2 ((by decide : ∀ a (p : {p : Walk (cycleGraph 6) a a // p.length < 6}),
      p.1.edges.Nodup → p.1 = .nil) a ⟨p, e ▸ l⟩ q.1.1.1)
