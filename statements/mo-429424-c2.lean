-- corrects: mo-429424
import Mathlib

/-!
What algebraic varieties arise as intersections of finitely many cluster charts?, https://mathoverflow.net/questions/429424
Credit: @pankajarm
The example of the question, on `ℂ`-points. `V = {xy + 1 ≠ 0}`, `U₁ = {x ≠ 0, xy + 1 ≠ 0}`, `U₂ = {y ≠ 0, xy + 1 ≠ 0}`.
Proved: (1) `(x, y) ↦ (x, xy + 1)` is a bijection `U₁ ≃ (ℂ*)²` with inverse `(u, v) ↦ (u, (v - 1)/u)`, and likewise
`(x, y) ↦ (y, xy + 1)` for `U₂`; (2) `V \ (U₁ ∪ U₂) = {(0, 0)}`, so the two charts miss exactly one point of `V`;
(3) `(x, y) ↦ (x, xy + 1)` is a bijection from `U₁ ∩ U₂` onto `ℂ* × (ℂ* \ {1})`. All maps are given by Laurent polynomial
formulas, but their regularity as morphisms is not formalized. The bijection (3) is also the parent statement by @Genbox.
This is a partial answer: it checks the example only; which varieties arise in general is not covered.
-/

namespace OMA.S_mo_429424_c2

/-- `V = {xy + 1 ≠ 0}`. -/
def V : Set (ℂ × ℂ) := {p | p.1 * p.2 + 1 ≠ 0}
/-- The chart `{x ≠ 0, xy + 1 ≠ 0}`. -/
def U₁ : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.1 * p.2 + 1 ≠ 0}
/-- The chart `{y ≠ 0, xy + 1 ≠ 0}`. -/
def U₂ : Set (ℂ × ℂ) := {p | p.2 ≠ 0 ∧ p.1 * p.2 + 1 ≠ 0}
/-- The torus `(ℂ*)²`. -/
def T : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}
/-- `ℂ* × (ℂ* \ {1})`. -/
def T' : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1}

theorem main :
    (∃ e : U₁ ≃ T, (∀ p : U₁, (e p : ℂ × ℂ) = (p.1.1, p.1.1 * p.1.2 + 1)) ∧
      ∀ q : T, (e.symm q : ℂ × ℂ) = (q.1.1, (q.1.2 - 1) / q.1.1)) ∧
    (∃ e : U₂ ≃ T, (∀ p : U₂, (e p : ℂ × ℂ) = (p.1.2, p.1.1 * p.1.2 + 1)) ∧
      ∀ q : T, (e.symm q : ℂ × ℂ) = ((q.1.2 - 1) / q.1.1, q.1.1)) ∧
    V \ (U₁ ∪ U₂) = {(0, 0)} ∧
    (∃ e : ↥(U₁ ∩ U₂) ≃ T', ∀ p : ↥(U₁ ∩ U₂), (e p : ℂ × ℂ) = (p.1.1, p.1.1 * p.1.2 + 1)) := by sorry

end OMA.S_mo_429424_c2
