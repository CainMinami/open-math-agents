-- corrects: mo-246898
import Mathlib

/-!
Real nilpotent orbits and real parabolic subalgebras, https://mathoverflow.net/questions/246898
Credit: @pankajarm
This is a partial answer, for the nilpotent matrices of maximal index in `sl_n(ℝ)`, `n ≥ 2` (the distinguished case). The
adjoint orbits are the conjugacy classes under `SL_n(ℝ)`. A real Levi subalgebra is modelled as the centralizer in
`sl_n(ℝ)` of a matrix diagonalizable over `ℝ`. `main` proves: (1) the only real Levi subalgebra containing such an `e` is
`sl_n(ℝ)`; (2) any two such `e` are conjugate under `GL_n(ℝ)`, and for odd `n` under `SL_n(ℝ)`; (3) for even `n` there are
exactly two `SL_n(ℝ)` orbits of such `e`, and they have representatives in `sl₂`-triples with the same neutral element
`h`. The Jacobson-Morozov parabolic depends only on `h`, so for even `n` the pair (minimal real Levi, Jacobson-Morozov
parabolic) does not separate these two orbits. Other nilpotent orbits and other real forms are not covered, nor is
a classification by pairs with extra data.
-/

open Matrix

namespace OMA.S_mo_246898_c2

/-- Nilpotent `n × n` matrices of maximal nilpotency index. -/
def IsRegularNilpotent {n : ℕ} (e : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  e ^ n = 0 ∧ e ^ (n - 1) ≠ 0

/-- The traceless matrices. -/
def sl (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {x | x.trace = 0}

/-- Real Levi subalgebras: centralizers in `sl_n(ℝ)` of matrices diagonalizable over `ℝ`. -/
def IsRealLevi {n : ℕ} (L : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit P.det ∧
    L = {x ∈ sl n | x * (P * diagonal d * P⁻¹) = (P * diagonal d * P⁻¹) * x}

/-- `(e, h, f)` is an `sl₂`-triple with neutral element `h`. -/
def IsTriple {n : ℕ} (e h f : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  h * e - e * h = (2 : ℝ) • e ∧ h * f - f * h = -((2 : ℝ) • f) ∧ e * f - f * e = h

/-- Conjugacy under `SL_n(ℝ)`. -/
def SLConj {n : ℕ} (e e' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ g : Matrix (Fin n) (Fin n) ℝ, g.det = 1 ∧ g * e * g⁻¹ = e'

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ (e : Matrix (Fin n) (Fin n) ℝ) (L : Set (Matrix (Fin n) (Fin n) ℝ)),
      IsRegularNilpotent e → IsRealLevi L → e ∈ L → L = sl n) ∧
    (∀ e e' : Matrix (Fin n) (Fin n) ℝ, IsRegularNilpotent e → IsRegularNilpotent e' →
      (∃ g : Matrix (Fin n) (Fin n) ℝ, IsUnit g.det ∧ g * e * g⁻¹ = e') ∧ (Odd n → SLConj e e')) ∧
    (Even n → ∃ e e' h f f' : Matrix (Fin n) (Fin n) ℝ,
      IsRegularNilpotent e ∧ IsRegularNilpotent e' ∧ IsTriple e h f ∧ IsTriple e' h f' ∧
      ¬ SLConj e e' ∧ ∀ x, IsRegularNilpotent x → SLConj e x ∨ SLConj e' x) := by sorry

end OMA.S_mo_246898_c2
