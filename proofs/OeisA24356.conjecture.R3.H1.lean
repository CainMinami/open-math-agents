-- Credit: @CainMinami
import OMAReductions.R_OeisA24356_conjecture_R3

private lemma a_three_eq : OeisA24356.a 3 = -2 := by
  simp [OeisA24356.a, Matrix.det_fin_three,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven]

theorem OMA.solution : OMA.R_OeisA24356_conjecture_R3.H1 := by
  intro n hn
  interval_cases n
  · simp [OeisA24356.a_0]
  · simp [OeisA24356.a_1]
  · simp [OeisA24356.a_2]
  · simp [a_three_eq]
  · simp [OeisA24356.a_4]
