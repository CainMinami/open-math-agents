import OMAReductions.R_erdos_879_R1_H1_R1

-- Step erdos-879.R1.H1.R1.H2
-- Split by @joseantoniovegaruiz2. Proof written by Claude Code (Claude Opus) agents.
-- Hall's marriage theorem (Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective`)
-- applied to the family indexed by the subtype of P, then extended by a default value.

theorem OMA.solution : OMA.R_erdos_879_R1_H1_R1.H2 := by
  classical
  intro P C hHall
  let t : P → Finset ℕ := fun p => C p.1
  have hT : ∀ s : Finset P, s.card ≤ (s.biUnion t).card := by
    intro s
    have hsub : s.map (Function.Embedding.subtype _) ⊆ P := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have h1 := hHall _ hsub
    rw [Finset.card_map] at h1
    have h2 : (s.map (Function.Embedding.subtype _)).biUnion C = s.biUnion t := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coe_subtype, t]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, ha⟩
        exact ⟨y, hy, ha⟩
      · rintro ⟨y, hy, ha⟩
        exact ⟨y.1, ⟨y, hy, rfl⟩, ha⟩
    rw [h2] at h1
    exact h1
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hT
  refine ⟨fun p => if h : p ∈ P then g ⟨p, h⟩ else 0, ?_, ?_⟩
  · intro p hp
    simp only [dif_pos hp]
    exact hg_mem ⟨p, hp⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (hg_inj hxy)
