-- corrects: mo-210236
import Mathlib

/-!
# Inequality in a shape of inclusion exclusion formula

Source: https://mathoverflow.net/questions/210236, asked by Marek Adamczyk.

What the source asks. There are nine numbers a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃ with
a₁ + a₂ + a₃ ≤ 1, b₁ + b₂ + b₃ ≤ 1 and c₁ + c₂ + c₃ ≤ 1. The asker can prove a first inequality
and asks how to show the second one, L ≤ R, where L is the inclusion-exclusion shaped expression
below and R = (1 - a₁ - a₂ - a₃)(1 - b₁ - b₂ - b₃)(1 - c₁ - c₂ - c₃). In the comments, answering
Brendan McKay, the asker confirms that the numbers are non-negative. He adds one more assumption that
may be made: b_r + c_r ≤ 1 - (a₁ + a₂ + a₃) for each row r, "and symmetrically when swapping a, b, c".
He says he does not know whether it is needed. (The post also asks for references to similar
inequalities; that part is not a mathematical claim.)

The earlier statement mo-210236 left out the asker's extra row assumption. It was refuted by a point
that breaks that assumption, so it did not settle whether the inequality holds under everything the
asker allows.

How `main` matches the question. `lhs a b c` is the left side typed as in the post, and
`rhs a b c` is the right side. The indices 1, 2, 3 are `0, 1, 2 : Fin 3`. The sums written
`i ≠ j` run over ordered pairs of different indices. The sum written `i ≠ j ≠ k` runs over ordered
triples of pairwise different indices, as in the earlier statement. This is the reading in which the
triple denominator 3 - b_i - c_i - a_j - c_j - a_k - b_k subtracts the six entries of the three rows
other than a_i, b_j, c_k. `PostHyp` is the hypotheses of the post with non-negativity. `RowHyp` is the
asker's extra assumption with its two symmetric versions: b_r + c_r ≤ 1 - Σa, a_r + c_r ≤ 1 - Σb and
a_r + b_r ≤ 1 - Σc for every row r. `main` is the conjunction of two parts.
(A) Under the hypotheses of the post alone, the inequality can fail. There is a point satisfying
`PostHyp` where every denominator of the left side is positive and R < L.
(B) Under all the asker's assumptions, `PostHyp` and `RowHyp`, L ≤ R. (These force every denominator
to be positive, so the real division needs no extra hypothesis.)
So the inequality is true exactly when the extra assumption is added, and that assumption is needed.

Prior work: the comments of Per Alexandersson (polynomial reformulation and computer algebra), Max
Alekseyev (Bonferroni inequalities), Brendan McKay (non-negativity) and the asker. The earlier
statement is pull request 63641 of this repository. Its refutation is proof pull request 63658 by
marcusbuffett, with the counterexample a = b = c = (2/5, 1/10, 2/5); part (A) uses the same point.
The statement was then rejected in community review issue 185556. No published proof of part (B) was
found.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_210236_c2

/-- The left side of the second inequality of the post:
1 - Σ a_i - Σ b_j - Σ c_k + Σ_{i≠j} 2 a_i b_j / (2 - b_i - a_j) + Σ_{j≠k} 2 b_j c_k / (2 - c_j - b_k)
+ Σ_{i≠k} 2 a_i c_k / (2 - c_i - a_k) - Σ_{i,j,k pairwise different} a_i b_j c_k /
(3 - b_i - c_i - a_j - c_j - a_k - b_k) · (2 / (2 - b_k - c_j) + 2 / (2 - a_k - c_i) +
2 / (2 - a_j - b_i)). -/
noncomputable def lhs (a b c : Fin 3 → ℝ) : ℝ :=
  1 - ∑ i, a i - ∑ j, b j - ∑ k, c k
    + ∑ i, ∑ j, (if i ≠ j then 2 * a i * b j / (2 - b i - a j) else 0)
    + ∑ j, ∑ k, (if j ≠ k then 2 * b j * c k / (2 - c j - b k) else 0)
    + ∑ i, ∑ k, (if i ≠ k then 2 * a i * c k / (2 - c i - a k) else 0)
    - ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        a i * b j * c k / (3 - b i - c i - a j - c j - a k - b k) *
          (2 / (2 - b k - c j) + 2 / (2 - a k - c i) + 2 / (2 - a j - b i)) else 0)

/-- The right side of the second inequality: (1 - a₁ - a₂ - a₃)(1 - b₁ - b₂ - b₃)(1 - c₁ - c₂ - c₃). -/
def rhs (a b c : Fin 3 → ℝ) : ℝ :=
  (1 - a 0 - a 1 - a 2) * (1 - b 0 - b 1 - b 2) * (1 - c 0 - c 1 - c 2)

/-- The hypotheses of the post: all nine numbers are non-negative (confirmed by the asker in the
comments), and the sum of the a's, of the b's and of the c's is at most 1. -/
def PostHyp (a b c : Fin 3 → ℝ) : Prop :=
  (∀ r, 0 ≤ a r ∧ 0 ≤ b r ∧ 0 ≤ c r) ∧ ∑ i, a i ≤ 1 ∧ ∑ i, b i ≤ 1 ∧ ∑ i, c i ≤ 1

/-- The extra assumption from the asker's comment: for every row r, b_r + c_r ≤ 1 - (a₁ + a₂ + a₃),
and the same with a, b, c permuted: a_r + c_r ≤ 1 - (b₁ + b₂ + b₃) and
a_r + b_r ≤ 1 - (c₁ + c₂ + c₃). -/
def RowHyp (a b c : Fin 3 → ℝ) : Prop :=
  ∀ r, b r + c r ≤ 1 - ∑ i, a i ∧ a r + c r ≤ 1 - ∑ i, b i ∧ a r + b r ≤ 1 - ∑ i, c i

/-- Every denominator in the left side is positive: those of the three pair sums (which include the
three inner denominators of the triple sum) and those of the triple sum. -/
def DenomsPos (a b c : Fin 3 → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 < 2 - b i - a j ∧ 0 < 2 - c i - b j ∧ 0 < 2 - c i - a j) ∧
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < 3 - b i - c i - a j - c j - a k - b k)

/-- (A) Under the hypotheses of the post alone (non-negative numbers, each of the three sums at most
1), the second inequality can fail, at a point where every denominator is positive.
(B) Under all the asker's assumptions, including the extra row assumption from the comments and its
symmetric versions, the second inequality L ≤ R holds. -/
theorem main :
    (∃ a b c : Fin 3 → ℝ, PostHyp a b c ∧ DenomsPos a b c ∧ rhs a b c < lhs a b c) ∧
    (∀ a b c : Fin 3 → ℝ, PostHyp a b c → RowHyp a b c → lhs a b c ≤ rhs a b c) := by
  sorry

end OMA.S_mo_210236_c2
