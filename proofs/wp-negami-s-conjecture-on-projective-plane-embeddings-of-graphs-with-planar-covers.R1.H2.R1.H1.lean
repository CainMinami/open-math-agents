import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H2_R1.H1 := by
  intro V _ G hcard hconn
  haveI := hconn.nonempty
  exact (Nat.card_pos.ne' hcard).elim
