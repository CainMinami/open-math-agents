import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R3
import Mathlib

/-
Proof of `ErdosMoser.erdos_moser_conjecture.R3.H2` (quartic, sextic, and octic exponent
exclusion `k ∈ {4, 6, 8}`).

We show `m ^ k < S_k(m)` for all `16 ≤ m` by induction on `m`. The base case `m = 16` is a
direct evaluation. For the step, `7 (n+1)^2 ≤ 8 n^2` for `16 ≤ n`, so `(n+1)^k ≤ (8/7)^(k/2) n^k`,
which is less than `2 n^k`.
-/

open ErdosMoser

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R3.H2 := by
  rintro k m - - hm - hk
  refine Nat.ne_of_gt ?_
  induction m, hm using Nat.le_induction with
  | base => rcases hk with rfl | rfl | rfl <;> decide
  | succ n hn ih =>
    rw [OMA.R_ErdosMoser_erdos_moser_conjecture_R3.powerSum_succ k n (by omega)]
    have h := Nat.pow_le_pow_left (show 7 * (n+1)^2 ≤ 8 * n^2 by nlinarith) (k/2)
    rcases hk with rfl | rfl | rfl <;> norm_num [mul_pow, ← pow_mul] at h <;> omega
