import OMAStatements.S_oeis_a326411_c2

open OMA.S_oeis_a326411_c2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a326411_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [table, if_neg (by omega), if_neg (by omega),
      show n - (n - 4) = 4 by omega, Nat.cast_sub (by omega : 4 ≤ n)]
    norm_num [Finset.sum_range_succ, marked, binom, Nat.factorial,
      fourth, fifth, sixth, show 1 ≠ n by omega, show 2 ≠ n by omega,
      show 3 ≠ n by omega, show 4 ≠ n by omega, show 5 ≠ n by omega]
    ring
  · intro n hn
    rw [table, if_neg (by omega), if_neg (by omega),
      show n - (n - 5) = 5 by omega, Nat.cast_sub (by omega : 5 ≤ n)]
    norm_num [Finset.sum_range_succ, marked, binom, Nat.factorial,
      fourth, fifth, sixth, show 1 ≠ n by omega, show 2 ≠ n by omega,
      show 3 ≠ n by omega, show 4 ≠ n by omega, show 5 ≠ n by omega]
    ring
  · intro n hn
    rw [table, if_neg (by omega), if_neg (by omega),
      show n - (n - 6) = 6 by omega, Nat.cast_sub (by omega : 6 ≤ n)]
    norm_num [Finset.sum_range_succ, marked, binom, Nat.factorial,
      fourth, fifth, sixth, show 1 ≠ n by omega, show 2 ≠ n by omega,
      show 3 ≠ n by omega, show 4 ≠ n by omega, show 5 ≠ n by omega, show 6 ≠ n by omega]
    ring
