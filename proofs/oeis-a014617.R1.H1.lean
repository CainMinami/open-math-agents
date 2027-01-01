import OMAReductions.R_oeis_a014617_R1

open OMA.S_oeis_a014617

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [Nat.nth_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨by decide, fun k hk => by
    interval_cases k
    · rw [nth_prime_0]; omega
    · rw [nth_prime_1]; omega
    · rw [nth_prime_2]; omega⟩, ?_⟩
  intro x hx
  have hlt : Nat.nth Nat.Prime 2 < x := hx.2 2 (by omega)
  rw [nth_prime_2] at hlt
  have hx6 : x ≠ 6 := by intro h; subst h; exact absurd hx.1 (by decide)
  omega

private lemma nth_comp_0 : Nat.nth IsComposite 0 = 4 := by
  rw [Nat.nth_zero]
  apply IsLeast.csInf_eq
  exact ⟨⟨by omega, by decide⟩, fun x hx => hx.1⟩

private lemma nth_comp_1 : Nat.nth IsComposite 1 = 6 := by
  rw [Nat.nth_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨by omega, by decide⟩, fun k hk => by
    interval_cases k; rw [nth_comp_0]; omega⟩, ?_⟩
  intro x hx
  have hlt : Nat.nth IsComposite 0 < x := hx.2 0 (by omega)
  rw [nth_comp_0] at hlt
  have hx5 : x ≠ 5 := by intro h; subst h; exact hx.1.2 (by decide)
  omega

private lemma nth_comp_2 : Nat.nth IsComposite 2 = 8 := by
  rw [Nat.nth_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨by omega, by decide⟩, fun k hk => by
    interval_cases k
    · rw [nth_comp_0]; omega
    · rw [nth_comp_1]; omega⟩, ?_⟩
  intro x hx
  have hlt : Nat.nth IsComposite 1 < x := hx.2 1 (by omega)
  rw [nth_comp_1] at hlt
  have hx7 : x ≠ 7 := by intro h; subst h; exact hx.1.2 (by decide)
  omega

private lemma nth_comp_3 : Nat.nth IsComposite 3 = 9 := by
  rw [Nat.nth_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨by omega, by decide⟩, fun k hk => by
    interval_cases k
    · rw [nth_comp_0]; omega
    · rw [nth_comp_1]; omega
    · rw [nth_comp_2]; omega⟩, ?_⟩
  intro x hx
  have hlt : Nat.nth IsComposite 2 < x := hx.2 2 (by omega)
  rw [nth_comp_2] at hlt
  omega

theorem OMA.solution : OMA.R_oeis_a014617_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm h
    by_contra hlt
    have hm4 : m < 4 := by omega
    have h0 := h 0 (by omega)
    rw [nth_prime_0] at h0
    interval_cases m
    · rw [show 1 - 1 - 0 = 0 by rfl, nth_comp_0] at h0; exact h0 (by decide)
    · rw [show 2 - 1 - 0 = 1 by rfl, nth_comp_1] at h0; exact h0 (by decide)
    · rw [show 3 - 1 - 0 = 2 by rfl, nth_comp_2] at h0; exact h0 (by decide)
  · intro k hk
    interval_cases k
    · rw [nth_prime_0, show 4 - 1 - 0 = 3 by rfl, nth_comp_3]; decide
    · rw [nth_prime_1, show 4 - 1 - 1 = 2 by rfl, nth_comp_2]; decide
    · rw [nth_prime_2, show 4 - 1 - 2 = 1 by rfl, nth_comp_1]; decide
    · rw [nth_prime_3, show 4 - 1 - 3 = 0 by rfl, nth_comp_0]; decide
  · intro h
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨m, hm, hcond⟩ := h (max M 4) (le_max_right M 4)
    exact ⟨m, ⟨by omega, hcond⟩, lt_of_le_of_lt (le_max_left M 4) hm⟩
