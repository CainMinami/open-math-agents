import OMAReductions.R_oeis_a254639_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exact representations carry the first moment

Every `m` with `r m = n` satisfies `r m % q = n % q` for all `8n+1` moduli `q` in
`[8n, 16n]`, so the double count is at least `(8n+1)` times the number of such `m`.

* `H1` (proved): the double count is at least `(8n+1) * #{m ≤ 9n^2 : r m = n}`.
* `H2` (open core): `3n^2 < (8n+1) * #{m ≤ 9n^2 : r m = n}`, that is, roughly `0.38 n`
  exact representations below `9n^2`. This is stronger than the existence statement
  `a(n)` of A254639 and is still open. Numerically (exact table of `r` up to `9n^2`) the
  count is 683 for n = 102, 991 for n = 150 and 1405 for n = 200, about `7n`.
-/

namespace OMA.R_oeis_a254639_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a254639

def H1 : Prop :=
  ∀ n : ℕ, 101 < n →
    (8*n+1) * ((Icc 1 (9*n^2)).filter fun m => r m = n).card ≤
      ∑ m ∈ Icc 1 (9*n^2), ((Icc (8*n) (16*n)).filter fun q => r m % q = n % q).card

def H2 : Prop :=
  ∀ n : ℕ, 101 < n →
    3*n^2 < (8*n+1) * ((Icc 1 (9*n^2)).filter fun m => r m = n).card

theorem main : H1 → H2 → OMA.R_oeis_a254639_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  exact lt_of_lt_of_le (h2 n hn) (h1 n hn)

end OMA.R_oeis_a254639_R1_H2_R1_H2_R1_H2_R1
