import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2

-- Step Erdos723.erdos_723.variants.eq_12.R2.H1.R2.H2
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The image of f misses exactly one element g of G, and the sum over G is
-- the sum over the image plus g, so the right-hand side is g, which f never takes.

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2.H2 := by
  intro G _ _ n hG f hf x
  classical
  set S : Finset G := Finset.univ.image f with hS
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hc : Sᶜ.card = 1 := by
    rw [Finset.card_compl, hG, hcard]; omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  have hsum : ∑ y : G, y = ∑ z, f z + g := by
    rw [← Finset.sum_add_sum_compl S (fun y => y), hg, Finset.sum_singleton, hS,
      Finset.sum_image (fun a _ b _ h => hf h)]
  rw [hsum, add_sub_cancel_left]
  intro h
  have hgS : g ∈ Sᶜ := by rw [hg]; exact Finset.mem_singleton_self g
  have hx : f x ∈ S := hS ▸ Finset.mem_image_of_mem f (Finset.mem_univ x)
  rw [h] at hx
  exact (Finset.mem_compl.mp hgS) hx
