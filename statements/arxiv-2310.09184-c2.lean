-- corrects: arxiv-2310.09184
import Mathlib

/-!
Associativity conditions for linear quasigroups and equivalence relations on binary trees,
https://arxiv.org/abs/2310.09184, Erkko Lehtonen and Tamás Waldhauser
Question (abstract): bracketing identities of a linear quasigroup are described by leaf depths modulo integers, the numbers of
classes of n-leaf binary trees form its associative spectrum, and "closed formulas for all their numbers of classes remain open".
Partial answer: the quasigroup x ∘ y = x - y on an abelian group `A` that has an element `a` with `a + a ≠ 0`. Two trees with the
same number of leaves give the same term function on `A` exactly when the right depths of their leaves agree modulo 2, and
for every n ≥ 2 the number of term functions given by n-leaf trees is exactly 2^(n-2).
This case is known (the spectrum of subtraction, studied by Csákány and Waldhauser); the other equivalence relations of the
paper are not covered.
Model: `eval t x k` evaluates the tree with its leaves, from left to right, replaced by x k, x (k+1), ...
The parent treated only leaf weights with a real parameter, where distinct trees are never equivalent.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2310_09184_c2

/-- Binary trees, that is, bracketings. -/
inductive Tree where
  | leaf
  | fork (left right : Tree)

/-- The number of leaves. -/
def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

/-- The right depths of the leaves, from left to right. -/
def rightDepths : Tree → List ℕ
  | .leaf => [0]
  | .fork l r => rightDepths l ++ (rightDepths r).map (· + 1)

/-- The term function of a bracketing for the operation `x - y`. -/
def eval {A : Type} [AddCommGroup A] : Tree → (ℕ → A) → ℕ → A
  | .leaf, x, k => x k
  | .fork l r, x, k => eval l x k - eval r x (k + leaves l)

theorem main : ∀ (A : Type) [AddCommGroup A], (∃ a : A, a + a ≠ 0) →
    (∀ t u : Tree, leaves t = leaves u →
      ((∀ x : ℕ → A, eval t x 0 = eval u x 0) ↔
        (rightDepths t).map (· % 2) = (rightDepths u).map (· % 2))) ∧
    ∀ n : ℕ, 2 ≤ n →
      {f : (ℕ → A) → A | ∃ t : Tree, leaves t = n ∧ f = fun x => eval t x 0}.ncard = 2 ^ (n - 2) := by sorry

end OMA.S_arxiv_2310_09184_c2
