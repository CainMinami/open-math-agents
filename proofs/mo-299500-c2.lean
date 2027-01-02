import OMAStatements.S_mo_299500_c2

open OMA.S_mo_299500_c2

/- 若有更大的团，取其中 k + 1 个顶点仍是团。故上界只需检查这一层。 -/
private theorem certify {n r k : ℕ} {edges : List ℕ} (w : Finset ℕ)
    (hw : IsClique n r edges w ∧ w.card = k)
    (hu : ∀ t ∈ (Finset.range n).powersetCard (k + 1),
      ¬ ∀ e ∈ t.powersetCard r, mask e ∈ edges) :
    HasCliqueNumber n r edges k := by
  refine ⟨⟨w, hw⟩, ?_⟩
  rintro m ⟨s, ⟨hs, hc⟩, rfl⟩
  by_contra! h
  have hp : 0 < (s.powersetCard (k + 1)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (Nat.succ_le_of_lt h)
  obtain ⟨t, ht'⟩ := Finset.card_pos.mp hp
  obtain ⟨ht, htcard⟩ := Finset.mem_powersetCard.mp ht'
  apply hu t (Finset.mem_powersetCard.mpr ⟨ht.trans hs, htcard⟩)
  intro e he
  obtain ⟨he', hecard⟩ := Finset.mem_powersetCard.mp he
  exact hc e (Finset.mem_powersetCard.mpr ⟨he'.trans ht, hecard⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_299500_c2.main := by
  refine ⟨certify {0, 1, 2, 3, 5} ?_ ?_,
    certify {2, 3, 4, 6, 7, 9} ?_ ?_,
    certify {0, 1, 2, 3} ?_ ?_,
    certify {1, 3, 5, 6} ?_ ?_,
    certify {0, 2, 4, 5, 6} ?_ ?_,
    certify {0, 1, 4, 6} ?_ ?_,
    certify {1, 2, 4, 5} ?_ ?_,
    certify {1, 3, 4, 7} ?_ ?_,
    certify {0, 2, 3, 4} ?_ ?_,
    certify {0, 1, 2, 3, 6} ?_ ?_,
    certify {0, 2, 3, 4, 5} ?_ ?_⟩
  all_goals
    try unfold IsClique
    decide +kernel
