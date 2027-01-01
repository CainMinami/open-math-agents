import OMAStatements.S_mo_352931_c2

open OMA.S_mo_352931_c2

theorem OMA.solution : type_of% @OMA.S_mo_352931_c2.main := by
  intro V G
  have greatest (k : ℕ) : IsGreatest (candidates G k) (truss G k) := by
    refine ⟨⟨sSup_le (fun H hH => hH.1), ?_⟩, fun H hH => le_sSup hH⟩
    intro u v huv
    obtain ⟨H, hH, he⟩ := SimpleGraph.sSup_adj.mp huv
    obtain ⟨f, hf, ht⟩ := hH.2 u v he
    have inc : H ≤ truss G k := le_sSup hH
    exact ⟨f, hf, fun i => ⟨inc (ht i).1, inc (ht i).2⟩⟩
  refine ⟨greatest, and_congr_right fun _ => ?_⟩
  constructor
  · intro h
    refine le_antisymm (greatest 3).1.1 ((greatest 3).2 ?_)
    refine ⟨le_rfl, ?_⟩
    intro u v he
    obtain ⟨w, hw⟩ := h u v he
    exact ⟨fun _ => w, fun i j _ => Fin.ext (by omega), fun _ => hw⟩
  · intro h u v he
    have hm := (greatest 3).1
    rw [h] at hm
    obtain ⟨f, _, hf⟩ := hm.2 u v he
    exact ⟨f 0, hf 0⟩
