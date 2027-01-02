import OMAStatements.S_arxiv_2302_07694_c2

open OMA.S_arxiv_2302_07694_c2

private def witness : Graph :=
  ⟨12, [(0,2),(1,0),(3,0),(4,1),(4,3),(5,4),(6,3),(6,10),
    (7,6),(7,11),(8,7),(10,9),(11,10)]⟩

set_option maxHeartbeats 4000000 in
private theorem computed : level [3,2,2] 4 = witness := by
  decide +kernel

private theorem connected : component witness 0 = List.range 12 := by
  decide +kernel

/-- The obstruction is four leaves in one connected component, independent
of how the even cycles can intersect. It refutes 4.10, not 5.3. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_07694_c2.main) := by
  intro h
  have hp : partition [3,2,2] := by
    simp [partition]
  have hs := (h [3,2,2] hp).2.1 4
  rw [computed] at hs
  have hz : 0 < witness.size := by decide
  have hl : leaves witness (List.range 12) = [2,5,8,9] := by decide +kernel
  rcases hs with h₁ | h₂ | h₃
  · have he := h₁ 0 hz
    simp [connected] at he
  · have he := h₂ 0 hz
    simp [connected, chain, hl] at he
  · have he := (h₃ 0 hz).1
    simp [connected, hl] at he
