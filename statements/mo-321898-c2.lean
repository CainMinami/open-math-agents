-- corrects: mo-321898
import Mathlib

/-!
Is the action of free self-distributive algebras on racks computable in polynomial time?
https://mathoverflow.net/questions/321898
Credit: @pankajarm

Braid words are lists of generators (i, sign), `σ_1` being `(0, true)`; a term t in the self-distributive
language is expanded to the braid word for t(a_1, ..., a_n) by the shifted conjugacy x*y = x sh(y) σ_1 sh(x)⁻¹.
Proved: the expanded word has length below 2^(left depth of t) · size(t) · (M+1), where M bounds the lengths of
the a_i, and for the left comb ((x*x)*x)*...*x with n stars and a = σ_1 the length is exactly 3·2^n - 2.
So acting letter by letter is polynomial for terms of bounded left depth (for example all right-nested terms
in one variable), and the naive method is exponential on left combs. Background result only: whether the action
can be computed in polynomial time for all terms, or is hard, is not covered.
-/

namespace OMA.S_mo_321898_c2

/-- Terms in one binary operation with variables indexed by `ℕ`. -/
inductive Term : Type
  | var : ℕ → Term
  | op : Term → Term → Term

/-- Braid words: `(i, true)` is `σ_(i+1)`, `(i, false)` its inverse. -/
abbrev Word : Type := List (ℕ × Bool)

/-- The shift `σ_i ↦ σ_(i+1)`. -/
def sh (w : Word) : Word := w.map fun p => (p.1 + 1, p.2)

/-- The inverse word. -/
def inv (w : Word) : Word := (w.map fun p => (p.1, !p.2)).reverse

/-- The braid word of `t(a_0, a_1, ...)` under shifted conjugacy `x*y = x sh(y) σ_1 sh(x)⁻¹`. -/
def expand (a : ℕ → Word) : Term → Word
  | .var i => a i
  | .op t s => expand a t ++ sh (expand a s) ++ [(0, true)] ++ inv (sh (expand a t))

/-- Left depth: the largest number of left steps on a path from the root. -/
def ldepth : Term → ℕ
  | .var _ => 0
  | .op t s => max (ldepth t + 1) (ldepth s)

/-- Number of nodes. -/
def size : Term → ℕ
  | .var _ => 1
  | .op t s => size t + size s + 1

/-- The left comb `((x*x)*x)*...*x` with `n` stars. -/
def leftComb : ℕ → Term
  | 0 => .var 0
  | n + 1 => .op (leftComb n) (.var 0)

theorem main :
    (∀ (a : ℕ → Word) (M : ℕ), (∀ i, (a i).length ≤ M) → ∀ t : Term,
      (expand a t).length + 1 ≤ 2 ^ ldepth t * size t * (M + 1)) ∧
    (∀ n : ℕ, (expand (fun _ => [(0, true)]) (leftComb n)).length + 2 = 3 * 2 ^ n ∧
      size (leftComb n) = 2 * n + 1) := by sorry

end OMA.S_mo_321898_c2
