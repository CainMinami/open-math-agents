-- corrects: mo-194963-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/194963

Corrected formalization of MathOverflow 194963 on signatures of Latin squares and their
extremal cases.

What was missing in `mo-194963` and `mo-194963-c2`:
The original question defines the signature `(c_1, ..., c_n)` of an `n x n` Latin square
(where `c_k` counts cuts of rank `k`, i.e. permutations of cells hitting exactly `k`
distinct symbols) and asks whether minimizing one entry `c_k` corresponds to maximizing
another entry `c_l` (and vice versa), highlighting `(k, l) = (3, 2)` and `(k, l) = (n - 1, n)`
where the correspondence holds for all `n <= 7`. The first statement `mo-194963` only checked
the quoted signatures for `Z/4`, the Klein four-group, and `Z/5`. The edition `mo-194963-c2`
omitted signatures, cuts, general order `n`, and extremality altogether, only relating a single
`7 x 7` table to the Fano-plane Steiner square and `GL(3, F_2)`.

Here we formalize Latin squares, signatures, and minimality/maximality of `c_k` for general
order `n`, and state the resolution of both main extremal questions:
1. For `(3, 2)`, there is an order `n >= 4` at which both a `c_2`-maximizer and a
   `c_3`-minimizer exist, yet no Latin square simultaneously minimizes `c_3` and maximizes
   `c_2` (refuting both implications between `c_3` minimal and `c_2` maximal).
2. For `(n - 1, n)`, there is an order `n >= 4` and a Latin square minimizing `c_{n - 1}`
   that does not maximize `c_n` (refuting the correspondence between `c_{n - 1}` minimal
   and `c_n` maximal).
-/

namespace OMA.S_mo_194963_c3

/-- A Latin square of order `n` on `Fin n`: every row and every column is a bijection. -/
structure LatinSquare (n : ℕ) where
  entry : Fin n → Fin n → Fin n
  row_bijective : ∀ i, Function.Bijective (entry i)
  col_bijective : ∀ j, Function.Bijective (fun i => entry i j)

/-- The `k`-th signature entry `c_k` of a Latin square `L` of order `n`: the number of cuts
(permutations `σ` of `Fin n`, selecting cells `(i, σ i)`) whose rank (the number of distinct
symbols among `L.entry i (σ i)`) equals `k`. -/
def sig {n : ℕ} (L : LatinSquare n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    (Finset.univ.image fun i => L.entry i (σ i)).card = k).card

/-- `L` minimizes `c_k` among all Latin squares of order `n`. -/
def MinimizesSig (n k : ℕ) (L : LatinSquare n) : Prop :=
  ∀ M : LatinSquare n, sig L k ≤ sig M k

/-- `L` maximizes `c_k` among all Latin squares of order `n`. -/
def MaximizesSig (n k : ℕ) (L : LatinSquare n) : Prop :=
  ∀ M : LatinSquare n, sig M k ≤ sig L k

theorem main :
    (∃ n ≥ 4,
      (∀ L : LatinSquare n, ¬ (MinimizesSig n 3 L ∧ MaximizesSig n 2 L)) ∧
      (∃ L : LatinSquare n, MaximizesSig n 2 L) ∧
      (∃ L : LatinSquare n, MinimizesSig n 3 L)) ∧
    (∃ n ≥ 4, ∃ L : LatinSquare n, MinimizesSig n (n - 1) L ∧ ¬ MaximizesSig n n L) := by
  sorry

end OMA.S_mo_194963_c3
