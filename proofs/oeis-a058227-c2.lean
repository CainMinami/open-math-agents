import OMAStatements.S_oeis_a058227_c2

open OMA.S_oeis_a058227_c2

private theorem first : 6 ≤ a 1 := by
  let s : Finset (Fin 2 → Fin (order 1)) := {![⟨1, by decide⟩, ⟨2, by decide⟩], ![⟨1, by decide⟩, ⟨3, by decide⟩], ![⟨1, by decide⟩, ⟨4, by decide⟩]}
  have hs : s ⊆ paths 1 2 := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      decide
  have hc : s.card = 3 := by unfold s; decide
  have h := Finset.card_le_card hs
  rw [hc] at h
  unfold a
  calc
    6 ≤ 2 * (paths 1 2).card := by omega
    _ ≤ _ := Finset.single_le_sum (f := fun k => k * (paths 1 k).card)
      (fun _ _ => Nat.zero_le _) (show 2 ∈ Finset.range (order 1) by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058227_c2.main) := by
  rintro ⟨h, _, _, _⟩
  have he : a 1 = 4 := (h 1).trans (by decide)
  exact absurd (he ▸ first : 6 ≤ 4) (by decide)
