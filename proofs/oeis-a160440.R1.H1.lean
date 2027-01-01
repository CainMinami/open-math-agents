import OMAReductions.R_oeis_a160440_R1

open OMA.S_oeis_a160440

private lemma mem_iff_mod100 (p : ℕ) :
    p ∈ a160440Set ↔ (p.Prime ∧ (p + 4).Prime ∧ (p % 100 = 97 ∨ p % 100 = 99)) := by
  unfold a160440Set
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hp4, hdiv⟩
    have hge96 : 96 ≤ p % 100 := by omega
    have hp_ne2 : p ≠ 2 := by rintro rfl; omega
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    exact ⟨hp, hp4, by omega⟩
  · rintro ⟨hp, hp4, hmod⟩
    exact ⟨hp, hp4, by omega⟩

theorem OMA.solution : OMA.R_oeis_a160440_R1.H1 := by
  have h97 : 97 ∈ a160440Set := ⟨by norm_num, by norm_num, by omega⟩
  have h397 : 397 ∈ a160440Set := ⟨by norm_num, by norm_num, by omega⟩
  refine ⟨mem_iff_mod100, ⟨h97, h397⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  obtain ⟨k, hk, hpair⟩ := hunb (max (N / 100 + 2) 5) (Nat.le_max_right _ 5)
  have hk_gt : N / 100 + 2 ≤ k := le_trans (Nat.le_max_left _ 5) hk
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨100 * k - 3, ⟨h1, ?_, by omega⟩, by omega⟩
    convert h2 using 1; omega
  · refine ⟨100 * k - 1, ⟨h1, ?_, by omega⟩, by omega⟩
    convert h2 using 1; omega
