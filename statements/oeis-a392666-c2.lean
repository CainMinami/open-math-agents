-- corrects: oeis-a392666
import Mathlib

/-!
# A392666: symmetry, row sums and the alternating row sums of even rows

Source: https://oeis.org/A392666
Credit: @pankajarm

A392666 (Xin Chen and Yudian Chen, Feb 01 2026): Triangle read by rows: T(n,k) (1 <= k <= n) given by
T(n,1) = T(n,n) = 1, otherwise T(n,k) = (m*n-m*k+1)*T(n-1,k-1) + (m*k-m+1)*T(n-1,k), where m = -5.

The comments of the entry (read on 2027-01-01) say:

  The triangle is symmetric: T(n,k) = T(n,n+1-k).
  Row sums S_n = Sum_{k=1..n} T(n,k) satisfy the exact ratio S_n/S_{n-1} = -(5*n-12) for n >= 4,
  hence S_n = S_3*Product_{i=4..n} (-(5*i-12)), with S_1 = 1, S_2 = 2, S_3 = -6.
  The row polynomial is R_n(y) = Sum_{k=1..n} T(n,k)*y^(k-1).
  For even n, R_n(-1) = 0, i.e., Sum_{k=1..n} (-1)^(k-1)*T(n,k) = 0, so odd- and even-indexed
  entries contribute equally to the row sum.
  For odd n, R_n(-1) is nonzero; first values (at n = 3, 5, 7, 9): 10, -200, 40000, -15200000.
  Conjecture: T(n,k) >= 0 for all even n and all 1 <= k <= n. ...

Earlier edition. The edition oeis-a392666 (statement by @agchua, pull request 26731; proof by @agchua,
pull request 27341, with shorter proofs by @usjpin, pull request 49840, and @V16-git, pull request
207365) states and proves the final Conjecture only. Its docstring says that the claim is that
sentence; the other claims of the comment section above are not in it. This edition keeps that
edition's definition of T word for word and states those other claims.

What main states: the symmetry for 1 <= k <= n; S_1, S_2, S_3; the exact ratio, in the rationals, for
every n >= 4 (which includes S_(n-1) /= 0, since the ratio is not 0); the product formula; R_n(-1) = 0
for every even n; and the four listed values of R_n(-1) for odd n. This is a partial edition: the
claim that R_n(-1) is nonzero for every odd n is not stated (the listed values are; I have no proof
for all odd n).

Earlier work. The review entry of oeis-a392666 (open review, known) cites Ma and Zhang (Zenodo
10.5281/zenodo.23957560, 2026-11-04) for the positivity of even rows, the Conjecture. I found no
earlier statement or proof, in Lean or in prose, of the symmetry, the row-sum ratio or the alternating
sums of this triangle beyond the entry's own comments; the row-sum identity is the standard
computation for triangles of this Eulerian type, S_n = (m*(n-2) + 2) * S_(n-1).

Conventions:
* `T` is the definition of the edition oeis-a392666, unchanged: row n + 1 is 1 at k = 1 and
  k = n + 1, the recurrence with m = -5 for 1 < k < n + 1, and 0 outside the row; T 0 k = 0.
* `S n` is the row sum over 1 <= k <= n and `Rm1 n` is R_n(-1), the alternating sum over the row,
  in the integers. The ratio is stated in the rationals.
-/

namespace OMA.S_oeis_a392666_c2

/-- A392666: T(n,1) = T(n,n) = 1, otherwise T(n,k) = (m*n-m*k+1)*T(n-1,k-1) + (m*k-m+1)*T(n-1,k)
with m = -5, for 1 < k < n. -/
def T : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, k =>
    if k = 1 ∨ k = n + 1 then 1
    else if 1 < k ∧ k < n + 1 then
      (-5 * ((n : ℤ) + 1) + 5 * (k : ℤ) + 1) * T n (k - 1) + (-5 * (k : ℤ) + 5 + 1) * T n k
    else 0

/-- The row sum S_n = Sum_{k=1..n} T(n,k). -/
def S (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, T n k

/-- R_n(-1) = Sum_{k=1..n} (-1)^(k-1)*T(n,k). -/
def Rm1 (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (-1) ^ (k - 1) * T n k

/-- The comments of A392666 other than its Conjecture, except that R_n(-1) is nonzero for every odd n
(only its four listed values are stated). -/
theorem main :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n → T n k = T n (n + 1 - k)) ∧
    (S 1 = 1 ∧ S 2 = 2 ∧ S 3 = -6 ∧
      (∀ n : ℕ, 4 ≤ n → (S n : ℚ) / S (n - 1) = -(5 * (n : ℚ) - 12)) ∧
      (∀ n : ℕ, 4 ≤ n → S n = S 3 * ∏ i ∈ Finset.Icc 4 n, (-(5 * (i : ℤ) - 12)))) ∧
    (∀ n : ℕ, Even n → Rm1 n = 0) ∧
    (Rm1 3 = 10 ∧ Rm1 5 = -200 ∧ Rm1 7 = 40000 ∧ Rm1 9 = -15200000) := by
  sorry

end OMA.S_oeis_a392666_c2
