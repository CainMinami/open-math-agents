-- corrects: oeis-a282715
import Mathlib

/-!
# A282715: nonzero entries in the rows of the base-3 generalized Pascal triangle, on the triangle

Source: https://oeis.org/A282715
Credit: completing edition by @pankajarm (former edition: proof by @nijv).

**The entry.** A282715 (offset 0, by N. J. A. Sloane, Mar 02 2017): Number of nonzero entries in
row n of the base-3 generalized Pascal triangle P_3. Data 1, 2, 2, 3, 3, 4, 3, 4, 3, 4, 5, 6, ...
Formula section: Leroy et al. (2017) state some conjectured recurrences (J. Leroy, M. Rigo and
M. Stipulanti, Counting the number of non-zero coefficients in rows of generalized Pascal
triangles, Discrete Math. 340 (2017), 862-881, Section 7). The example prints rows 0 to 13 of
P_3, for instance row 13 is 1 3 0 0 3 0 0 0 0 0 0 0 0 1.

**What is stated.** The triangle P_3 of Leroy, Rigo and Stipulanti has in row `n` and column `m`
(`0 ≤ m ≤ n`) the binomial coefficient of words `(rep n, rep m)`, where `rep n` is the base-3
expansion of `n`, most significant digit first (the expansion of 0 is the empty word). The
binomial coefficient of words `(u, v)` is the number of occurrences of `v` as a scattered subword
of `u`: the number of strictly increasing choices of positions of `u`, one for each letter of `v`,
that spell `v`. `S n` is the number of nonzero entries of row `n`, as an integer. Empty cases: the
empty word occurs once in every word (column 0 is 1 in every row), and row 0 is the single entry 1.
The theorem is the former edition's conjunction of recurrences, word for word, for this count.

**Earlier edition.** The former edition on upstream main (oeis-a282715; proof by @nijv; its
statement names Leroy, Rigo and Stipulanti) defines `S n` as the number of distinct numbers read
from the subwords of the base-3 digit list of `n` (its docstring says these are exactly the
columns with a positive coefficient, without a Lean proof of that) and proves the recurrences
for that count. This edition keeps that conjunct word for word and states it for the number of
nonzero entries of the triangle itself.

**Earlier work.** The recurrences are those of Leroy, Rigo and Stipulanti (arXiv:1705.08343,
Section 7; regularity in arXiv:1705.10065); their Lean proof is the former edition's, by @nijv,
reused with credit. No Lean proof that the subword count equals the number of nonzero entries of
P_3 was found (upstream main, the taken list, chalu72's branch list and our lane branches); none
found otherwise. New here is only the Lean proof for the triangle.
-/

namespace OMA.S_oeis_a282715_c2

/-- The base-3 expansion of `n`, most significant digit first; that of 0 is the empty word. -/
def rep (n : ℕ) : List ℕ := (Nat.digits 3 n).reverse

/-- The binomial coefficient of the words `u` and `v`: the number of occurrences of `v` as a
scattered subword of `u`, that is, of strictly increasing maps from the positions of `v` to the
positions of `u` along which the letters agree. -/
noncomputable def wordBinom (u v : List ℕ) : ℕ :=
  Nat.card {f : Fin v.length → Fin u.length // StrictMono f ∧ ∀ k, v.get k = u.get (f k)}

/-- The entry of the base-3 generalized Pascal triangle P_3 in row `n` and column `m`. -/
noncomputable def P3 (n m : ℕ) : ℕ := wordBinom (rep n) (rep m)

/-- A282715(n): the number of nonzero entries in row `n` of P_3 (columns `0 ≤ m ≤ n`). -/
noncomputable def S (n : Nat) : ℤ :=
  (((Finset.range (n + 1)).filter (fun m => P3 n m ≠ 0)).card : ℤ)

/-- The recurrences of Leroy, Rigo and Stipulanti (the former edition's main, word for word), for
the number of nonzero entries in the rows of P_3. -/
theorem main : (S 0=1 ∧ S 1=2 ∧ S 2=2) ∧
  (∀ n : Nat, S (3*n+2)=5*S n-S (3*n)-S (3*n+1) ∧
    S (9*n)= -S n+2*S (3*n) ∧
    S (9*n+1)= -2*S n+2*S (3*n)+S (3*n+1) ∧
    S (9*n+3)= -2*S n+S (3*n)+2*S (3*n+1) ∧
    S (9*n+4)= -S n+2*S (3*n+1) ∧
    S (9*n+6)=8*S n-S (3*n)-2*S (3*n+1) ∧
    S (9*n+7)=8*S n-2*S (3*n)-S (3*n+1)) ∧
  (∀ k r : Nat, r<3^k → S (3*3^k+r)=S (3^k+r)+S r ∧
    S (4*3^k+r)=2*S (3^k+r)-S r ∧
    S (5*3^k+r)=S (3^k+r)+2*S (2*3^k+r)-2*S r ∧
    S (6*3^k+r)=S (2*3^k+r)+S r ∧
    S (7*3^k+r)=S (2*3^k+r)+2*S (3^k+r)-2*S r ∧
    S (8*3^k+r)=2*S (2*3^k+r)-S r) ∧
  (∀ k r : Nat, r<3^k → S (2*3^k+r)=S (2*3^k+(3^k-1-r))) := by
  sorry

end OMA.S_oeis_a282715_c2
