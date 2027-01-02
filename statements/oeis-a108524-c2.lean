-- corrects: oeis-a108524
import Mathlib

/-!
# A108524: ordered rooted trees with n generators, their generating function and Mathar's recurrence

Source: https://oeis.org/A108524
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @pattie7703).

**The entry.** A108524 (offset 1), Number of ordered rooted trees with n generators; data 1, 2, 7,
32, 166, 926, 5419, 32816, 203902, ... Comment: A generator is a leaf or a node with just one child.
Formula section:
  G.f.: (sqrt(4*x^2-8*x+1) - 1)/(2*x-4).
  Conjecture: 2*n*a(n) +(24-17*n)*a(n-1) +4*(4*n-9)*a(n-2) +4*(3-n)*a(n-3)=0. - R. J. Mathar, Nov 14 2011
  The o.g.f. A(x) is the series reversion of the rational function x*(1 - 2*x)/(1 - x^2). - Peter Bala

**What is stated.** An ordered rooted tree is a root with an ordered list of subtrees
(`OTree.node`). A generator is a vertex that is a leaf or has exactly one child. `gen t` is the
number of generators of t: 1 for the one-vertex tree, 1 + (that of the subtree) when the root has
one child (the root is a generator), and the sum over the subtrees when the root has two or more
children (`fGen l` is the sum of `gen` over a list l). Every tree has at least one generator (a
leaf), and a tree with n generators has at most 2n - 2 edges, so for each n there are finitely
many such trees (1, 2, 7 for n = 1, 2, 3: the one-vertex tree; the path with one edge and the
root with two leaves; ...). `a n` is their number (`Set.ncard`), with a 0 = 0. The theorem has two
conjuncts: (i) with Q the power series square root of 1 - 8x + 4x^2 with constant term 1,
(2x - 4) Sum_n a(n) x^n = Q - 1, the entry's g.f. with its denominator cleared; (ii) Mathar's
recurrence for the count, for every n >= 4, with the former edition's coefficients (expanded).

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 17503; proof by @pattie7703,
PR 19631, shortened in PRs 56295 and 384377) takes the g.f. as the definition, a(n) the coefficient
of x^n of (1 - sqrt(1 - 8x + 4x^2))/(4 - 2x), and proves the recurrence for its coefficients. This
edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name, and
adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's; the functional equation behind it (the reversion of
x(1 - 2x)/(1 - x^2), Peter Bala, with a Schroder-path description by Emeric Deutsch) is recorded in
the entry. For the coefficients of the g.f. (not the count of trees) the recurrence is proved in
Lean by the former edition. No Lean proof that the number of ordered trees with n generators has
the entry's g.f. was found (GitHub code search for A108524 and for generators of ordered trees in
Lean, the site's issues and pull requests with their bodies, the public-repository lists). New here
is only the Lean proof that the count has the entry's g.f., and with it the recurrence for the
count.
-/

namespace OMA.S_oeis_a108524_c2

open PowerSeries

/-- An ordered (plane) tree: a root with an ordered list of subtrees. -/
inductive OTree : Type
  | node : List OTree → OTree

namespace OTree

mutual
/-- The number of generators (leaves and vertices with exactly one child) of an ordered tree. -/
def gen : OTree → ℕ
  | node [] => 1
  | node [t] => gen t + 1
  | node (t :: u :: l) => fGen (t :: u :: l)
/-- The total number of generators of the trees of a list. -/
def fGen : List OTree → ℕ
  | [] => 0
  | t :: l => gen t + fGen l
end

end OTree

/-- The number of ordered rooted trees with n generators. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {t : OTree | t.gen = n}

/-- The g.f. of the entry for the count (denominator cleared), and Mathar's recurrence for the
count for n >= 4. -/
theorem main :
    (∀ Q : ℚ⟦X⟧, Q ^ 2 = 1 - 8 * X + 4 * X ^ 2 → constantCoeff Q = 1 →
      (2 * X - 4) * PowerSeries.mk (fun n => (a n : ℚ)) = Q - 1) ∧
    (∀ n : ℕ, 4 ≤ n →
      (2 * (n : ℚ)) * (a n : ℚ) + (-17 * (n : ℚ) + 24) * (a (n - 1) : ℚ)
        + (16 * (n : ℚ) - 36) * (a (n - 2) : ℚ) + (-4 * (n : ℚ) + 12) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a108524_c2
