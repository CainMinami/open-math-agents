-- corrects: mo-242219
import Mathlib

/-!
Effective "almost enumeration" of monotone boolean functions, https://mathoverflow.net/questions/242219
Credit: @pankajarm
Partial answer. Let `C = binom(n, n/2)`. An explicit decoder (a list of `C` clauses of `n + 1` bits each, read as a
monotone disjunctive normal form) maps the bit strings of length `(n + 1) C` exactly onto the monotone functions
`{0,1}^n → {0,1}`; by Sperner's theorem `C` clauses are enough. Conversely every map from `{0,1}^k` whose range contains all
monotone functions needs `k ≥ C`. So the explicit code is longer than optimal by a factor of at most `n + 1`.
The question asks for the additive error `O(n)`, which is left open here, and running time is not formalized.
-/

namespace OMA.S_mo_242219_c2

/-- Boolean functions of `n` variables; points and values are ordered by `false ≤ true`. -/
abbrev BoolFun (n : ℕ) := (Fin n → Bool) → Bool

/-- A code word: `binom(n, n/2)` clauses, each with one bit saying if it is in use and `n` bits for a point of the cube. -/
abbrev Code (n : ℕ) := Fin (n.choose (n / 2)) → Bool × (Fin n → Bool)

/-- The decoded function is true at `x` when `x` lies above the point of some clause in use. -/
def decode {n : ℕ} (t : Code n) : BoolFun n :=
  fun x => decide (∃ i, (t i).1 = true ∧ ∀ j, (t i).2 j ≤ x j)

theorem main : ∀ n : ℕ,
    Fintype.card (Code n) = 2 ^ ((n + 1) * n.choose (n / 2)) ∧
    (∀ f : BoolFun n, Monotone f ↔ ∃ t : Code n, decode t = f) ∧
    (∀ (k : ℕ) (g : (Fin k → Bool) → BoolFun n),
      (∀ f : BoolFun n, Monotone f → ∃ t, g t = f) → n.choose (n / 2) ≤ k) := by sorry

end OMA.S_mo_242219_c2
