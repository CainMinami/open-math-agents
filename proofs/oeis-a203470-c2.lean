import OMAStatements.S_oeis_a203470_c2

open OMA.S_oeis_a203470_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a203470_c2.main := by
  refine ⟨?_, ?_, by decide⟩
  · intro n _
    have h : a203470 (n + 1) = a203470 n * (n + 4).ascFactorial n := by
      unfold a203470
      rw [Finset.prod_range_succ, Nat.ascFactorial_eq_prod_range]
    exact ⟨h, _, h⟩
  · intro n hn
    have h : a203470 n = superfactorial (n - 1) * quotient n := by
      unfold a203470 superfactorial quotient
      rw [Nat.sub_add_cancel hn, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose',
        show k + 4 + k - 1 = 2 * k + 3 by omega]
    refine ⟨h, ⟨_, h⟩, ?_⟩
    have hp : 0 < superfactorial (n - 1) :=
      Finset.prod_pos fun k _ => Nat.factorial_pos k
    have hs : superfactorial n = superfactorial (n - 1) * n.factorial := by
      unfold superfactorial
      rw [Nat.sub_add_cancel hn, Finset.prod_range_succ]
    rw [hs, h, Nat.mul_dvd_mul_iff_left hp]
