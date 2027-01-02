import OMAReductions.R_OeisA24356_conjecture_R3

private lemma a_3 : OeisA24356.a 3 = -2 := by
  unfold OeisA24356.a
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven]

theorem OMA.solution : OMA.R_OeisA24356_conjecture_R3.H1 := by
  intro n hn
  match n with
  | 0 => simp [OeisA24356.a_0]
  | 1 => simp [OeisA24356.a_1]
  | 2 => simp [OeisA24356.a_2]
  | 3 => simp [a_3]
  | 4 => simp [OeisA24356.a_4]
  | _ + 5 => omega