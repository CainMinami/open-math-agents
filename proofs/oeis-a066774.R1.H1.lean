import OMAReductions.R_oeis_a066774_R1

-- Step oeis-a066774.R1.H1: hypothesis H1 of reduction oeis-a066774.R1
-- Credit: @granaria

namespace OMA.P_oeis_a066774_R1_H1

open OMA.S_oeis_a066774

private instance : DecidablePred IsTerm := fun m =>
  inferInstanceAs (Decidable (c m = 3))

private lemma a_eq_of_isTerm_of_count {n m : ℕ}
    (hm : IsTerm m) (hcnt : Nat.count IsTerm m = n - 1) : a n = m := by
  unfold a
  rw [← hcnt]
  exact Nat.nth_count hm

private lemma a1_eq : a 1 = 4 :=
  a_eq_of_isTerm_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma a2_eq : a 2 = 13 :=
  a_eq_of_isTerm_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma a3_eq : a 3 = 15 :=
  a_eq_of_isTerm_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma a4_eq : a 4 = 19 :=
  a_eq_of_isTerm_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

private lemma a5_eq : a 5 = 21 :=
  a_eq_of_isTerm_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

end OMA.P_oeis_a066774_R1_H1

theorem OMA.solution : OMA.R_oeis_a066774_R1.H1 := by
  open OMA.S_oeis_a066774 OMA.P_oeis_a066774_R1_H1 in
  refine ⟨⟨a1_eq, a2_eq, a3_eq, a4_eq, a5_eq⟩, ?_, ?_⟩
  · rw [a1_eq, a2_eq, a3_eq, a4_eq, a5_eq]
    omega
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨k, hk, hgap⟩ := h (max n 4) (le_max_right n 4)
    exact ⟨k, ⟨by omega, hgap⟩, by omega⟩
