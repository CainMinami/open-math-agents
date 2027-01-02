import OMAReductions.R_Erdos839_erdos_839_parts_i_R1_H2_R3

/-!
`H1` is exactly the eventually-convex case statement that the reduction module itself proves
as `eventually_convex_case` (convex case of the gap sequence: if `inc S` is bounded on the
tail it is eventually a constant `c ≥ 1`, the gaps are affine, and a block of `2c + 1`
consecutive gaps sums to a later gap, contradicting `hsid`; if `inc S` is unbounded, pick `L`
with `inc S L > 2M` and telescope to `n = max N (2L + 1)`). So the step is closed by applying
that lemma.
-/

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R3.H1 := by
  intro S h0 h1 hinc hsid hconv
  exact OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R3.eventually_convex_case h0 h1 hinc hsid hconv
