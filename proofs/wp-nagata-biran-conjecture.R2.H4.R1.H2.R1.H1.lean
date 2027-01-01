import OMAReductions.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1

/-!
The hypothesis `H1` of the reduction is the statement `OAI.SeshBridge.b1`, and that statement
is already proved inside the imported module, as `formal_quotient_finrank_le`: the jet maps
`R → S ⧸ m_S ^ n` are surjective with kernels the powers of an ideal, so a power of
`I.map τ` kills `S ⧸ m_S ^ N`; the map `R ⧸ I → S ⧸ I.map τ` induced by `τ` is then a
surjective `K`-linear map (surjectivity modulo `m_S ^ N` plus `m_S ^ N ≤ I.map τ`), and a
surjective linear map onto `S ⧸ I.map τ` gives the rank inequality. So the step is that lemma.
-/

theorem OMA.solution : OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1.H1 :=
  OAI.MaximalSeshadri.LocalComparison.formal_quotient_finrank_le
