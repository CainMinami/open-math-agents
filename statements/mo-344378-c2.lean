-- corrects: mo-344378
import Mathlib

/-!
Hilbert's solution of Waring's problem, https://mathoverflow.net/questions/344378
Credit: @pankajarm

The question asks for the strategy of Hilbert's proof. Its first half is algebraic, with no circle
method: find an identity writing `M * (x₁² + x₂² + x₃² + x₄²)^k` as a sum of `2k`-th powers of integer
linear forms, and feed Lagrange's four square theorem into it. `main` makes this half precise:
(1) for every `k`, such an identity together with Waring's theorem for `k` gives Waring's theorem
    for `2k`;
(2) the identities exist for `k = 2` (Liouville), `k = 3` (Fleck) and `k = 4` (Hurwitz);
(3) hence Waring's theorem holds for the exponents 4 and 8.
This is a partial answer. Hilbert proved that the identities exist for every `k`, and a further
argument passes from even exponents to all exponents; neither of these two steps is proved here.
-/

namespace OMA.S_mo_344378_c2

/-- Waring's theorem for the exponent `k`: some `g` works for all `n`. -/
def Waring (k : ℕ) : Prop :=
  ∃ g : ℕ, ∀ n : ℕ, ∃ l : List ℕ, l.length ≤ g ∧ (l.map (· ^ k)).sum = n

/-- A Hilbert identity of degree `2k` in four variables: an entry `(m, a, b, c, d)` of the list
stands for the term `m * (a x + b y + c z + d w) ^ (2k)`, with a natural number `m` as weight. -/
def HilbertIdentity (k : ℕ) : Prop :=
  ∃ (M : ℕ) (T : List (ℕ × ℤ × ℤ × ℤ × ℤ)), 0 < M ∧ ∀ x y z w : ℤ,
    (M : ℤ) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ^ k =
      (T.map fun t => (t.1 : ℤ) *
        (t.2.1 * x + t.2.2.1 * y + t.2.2.2.1 * z + t.2.2.2.2 * w) ^ (2 * k)).sum

/-- The algebraic half of Hilbert's method, and the exponents 4 and 8 as its outcome. -/
theorem main :
    (∀ k : ℕ, HilbertIdentity k → Waring k → Waring (2 * k)) ∧
    (HilbertIdentity 2 ∧ HilbertIdentity 3 ∧ HilbertIdentity 4) ∧
    (Waring 4 ∧ Waring 8) := by
  sorry

end OMA.S_mo_344378_c2
