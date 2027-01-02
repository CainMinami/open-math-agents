-- corrects: mo-416163
import Mathlib

/-!
Nontrivial Invariants of trilinear functionals, https://mathoverflow.net/questions/416163
Credit: @pankajarm
This is a partial answer: it proves a necessary condition and settles its boundary; triples with all three
inequalities strict are not covered. The necessary condition is from a comment of Will Sawin.
An invariant is a polynomial in the `a * b * c` coordinates of a tensor in `K^a ⊗ K^b ⊗ K^c` whose values do not change
under `SL(a,K) × SL(b,K) × SL(c,K)`; `HasInvariant K a b c` says that a nonconstant one exists. For every infinite field
`K` (so for `ℂ`, and for the real version of the question) `main` proves:
(1) if a nonconstant invariant exists then `a ≤ b*c`, `b ≤ a*c` and `c ≤ a*b`;
(2) if the dimensions are positive and one of these is an equality, then a nonconstant invariant exists
(the determinant of the flattening to a square matrix).
-/

namespace OMA.S_mo_416163_c2

/-- Coordinates of a tensor in `K^a ⊗ K^b ⊗ K^c`. -/
abbrev Tensor (K : Type) (a b c : ℕ) : Type := Fin a × Fin b × Fin c → K

/-- The action of a triple of matrices on tensors. -/
def act {K : Type} [Field K] {a b c : ℕ} (g : Matrix (Fin a) (Fin a) K) (h : Matrix (Fin b) (Fin b) K)
    (l : Matrix (Fin c) (Fin c) K) (T : Tensor K a b c) : Tensor K a b c :=
  fun q => ∑ p : Fin a × Fin b × Fin c, g q.1 p.1 * h q.2.1 p.2.1 * l q.2.2 p.2.2 * T p

/-- There is a nonconstant polynomial invariant of `SL(a,K) × SL(b,K) × SL(c,K)` on tensors. -/
def HasInvariant (K : Type) [Field K] (a b c : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin a × Fin b × Fin c) K,
    (∀ (g : Matrix (Fin a) (Fin a) K) (h : Matrix (Fin b) (Fin b) K) (l : Matrix (Fin c) (Fin c) K),
      g.det = 1 → h.det = 1 → l.det = 1 →
        ∀ T : Tensor K a b c, MvPolynomial.eval (act g h l T) P = MvPolynomial.eval T P) ∧
    ∀ z : K, P ≠ MvPolynomial.C z

theorem main :
    ∀ (K : Type) [Field K] [Infinite K] (a b c : ℕ),
      (HasInvariant K a b c → a ≤ b * c ∧ b ≤ a * c ∧ c ≤ a * b) ∧
      (0 < a → 0 < b → 0 < c → (a = b * c ∨ b = a * c ∨ c = a * b) → HasInvariant K a b c) := by sorry

end OMA.S_mo_416163_c2
