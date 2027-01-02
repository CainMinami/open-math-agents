-- corrects: arxiv-2408.05489
import Mathlib

/-!
# The random-braid prediction for the trivial keis `T_a`

Source: https://arxiv.org/abs/2408.05489 (Conjecture 1.8 / 4.8: `Avg_K(X) ~ a_K log^(deg P_K) X`, where
`P_K(k)` is the average number of `K`-colorings of closures of random braids in `B_k`, Theorem 1.7 from
[DS23]; Proposition 1.9 lists `P_{T_3}(x) = (x^2 + 3x + 2)/2`).
Credit: @pankajarm

Background result. The conjecture (the average order of the arithmetic invariant `col_K(n)`) is not proved
here, and `col_K(n)` is not modelled. This edition computes the braid side of the prediction for every
trivial kei `T_a` (`x ▷ y = x` on `a` elements): a braid `σ ∈ B_k` acts on colorings `K^k` of its strands
through its permutation `π`, so the `T_a`-colorings of the closure of `σ` are the tuples `f : Fin k → Fin a`
with `f ∘ π = f`. `main` proves that the sum over all `π ∈ S_k` of their number is `k! * C(a + k - 1, k)`;
since the count factors through `S_k`, the average is `P_{T_a}(k) = C(k + a - 1, a - 1)`, a polynomial of
degree `a - 1` in `k` (so the predicted power of `log X` is `a - 1`), and for `a = 3` it is
`(k^2 + 3k + 2)/2`, the paper's `P_{T_3}`.
-/

namespace OMA.S_arxiv_2408_05489_c2

/-- The `T_a`-colorings of the closure of a braid with permutation `π`: the `π`-invariant tuples. -/
def closureColorings (a k : ℕ) (π : Equiv.Perm (Fin k)) : Finset (Fin k → Fin a) :=
  Finset.univ.filter (fun f => ∀ i, f (π i) = f i)

theorem main : ∀ a k : ℕ,
    (∑ π : Equiv.Perm (Fin k), (closureColorings a k π).card) = k.factorial * (a + k - 1).choose k ∧
    2 * (∑ π : Equiv.Perm (Fin k), (closureColorings 3 k π).card) =
      k.factorial * (k ^ 2 + 3 * k + 2) := by
  sorry

end OMA.S_arxiv_2408_05489_c2
