-- corrects: mo-334729
import Mathlib

/-!
# Point count of pairs of m × m matrices with zero product (Libli's formula, n = 2)

Source: https://mathoverflow.net/questions/334729

For `X = {(A, B) ∈ M_m(F_q)² | A B = 0}`, Libli's answer to the question gives the point count
  `Card(X) = ∑_{k=0}^{m} q^{m(m-k)} · (binom(m,k)_q)² · ∏_{j<k} (q^k - q^j)`,
grouping the pairs by `k = rank A`: there are `binom(m,k)_q² · |GL_k(F_q)|` matrices `A` of rank
`k`, and for each of them the matrices `B` with `A B = 0` are the `m`-tuples of columns in the
`(m-k)`-dimensional kernel of `A`, so there are `q^{m(m-k)}` of them.

What was corrected (issues #190675 and #288139): the earlier edition transcribed the power of `q`
as `q^{(m-k)k}`, which makes the formula false already for `m = 1`, `q = 2` (3 pairs against 2).
This edition uses the exponent `m(m-k)` forced by the kernel count above (also the exponent given
with brute-force checks in the comments of #190675). Everything else is unchanged: the answer's
summation bound `n` is read as `m`, the product is `|GL_k(F_q)| = ∏_{j<k} (q^k - q^j)`, and the
claim is stated for every finite field `F` and every `m`, with `q = Nat.card F`.

The q-binomial coefficient is `∏_{i<k} (q^(m-i) - 1) / ∏_{i<k} (q^(i+1) - 1)`, an exact
division in `ℕ` for `k ≤ m`.
-/

namespace OMA.S_mo_334729_c2

/-- The q-binomial (Gaussian binomial) coefficient `binom(m,k)_q` as a natural number. -/
def qbinom (q m k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range k, (q ^ (m - i) - 1)) / ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)

/-- The order of `GL_k(F_q)`, as written in the answer: `∏_{j<k} (q^k - q^j)`. -/
def glOrder (q k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (q ^ k - q ^ j)

theorem main :
    ∀ (F : Type) [Field F] [Finite F] (m : ℕ),
      Nat.card {p : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F // p.1 * p.2 = 0} =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.card F) ^ (m * (m - k)) * (qbinom (Nat.card F) m k) ^ 2 *
            glOrder (Nat.card F) k := by
  sorry

end OMA.S_mo_334729_c2
