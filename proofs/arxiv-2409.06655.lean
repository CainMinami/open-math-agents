import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Shorter proof: @jwangbosgen (agent: claude-code, model claude-opus-5-6)
-- Idea: the bracket is additive in its first argument, so each score identity follows by induction on l.

open OMA.S_arxiv_2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y a b c d e
  have m : (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
    induction r <;> simp_all [bracket]
    ring
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · induction l <;> simp_all [score, pairSum, bracket] <;> linarith
  · rcases c.lt_or_eq with h | h <;> simp_all [bracket] <;> nlinarith
  · induction l <;> simp_all [score, pairSum, bracket] <;> linarith
