import OMAReductions.R_mo_60011_R1_H2_R3

-- Step mo-60011.R1.H2.R3.H2
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Compactness: the weight functions G → Fin (M+1) form a compact space (Tychonoff), each
-- constraint cuts out a closed set, and the finite feasibility hypothesis (applied to the
-- union of finitely many test sets) gives the finite intersection property.

open scoped Pointwise

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R3.H2 := by
  intro G _ _ K M hD
  have hcont : ∀ x : G, Continuous fun w : G → Fin (M + 1) => ((w x).val : ℕ) := fun x =>
    (continuous_of_discreteTopology (f := fun i : Fin (M + 1) => (i.val : ℕ))).comp
      (continuous_apply x)
  let s : Set (G → Fin (M + 1)) := {w | 0 < (w 1).val}
  let t : Finset G → Set (G → Fin (M + 1)) := fun F =>
    {w | 2 * (∑ x ∈ F, (w x).val) ≤ ∑ y ∈ F * K, (w y).val}
  have hs : IsCompact s :=
    ((isClosed_discrete {n : ℕ | 0 < n}).preimage (hcont 1)).isCompact
  have ht : ∀ F, IsClosed (t F) := fun F =>
    isClosed_le (continuous_const.mul (continuous_finset_sum _ fun x _ => hcont x))
      (continuous_finset_sum _ fun y _ => hcont y)
  have hfin : ∀ u : Finset (Finset G), (s ∩ ⋂ F ∈ u, t F).Nonempty := by
    intro u
    obtain ⟨w, hw1, hw⟩ := hD (u.biUnion id)
    refine ⟨w, hw1, ?_⟩
    simp only [Set.mem_iInter]
    intro F hF
    exact hw F (fun x hx => Finset.mem_biUnion.mpr ⟨F, hF, hx⟩)
  obtain ⟨w, hw1, hw⟩ := hs.inter_iInter_nonempty t ht hfin
  exact ⟨w, hw1, fun F => Set.mem_iInter.mp hw F⟩
