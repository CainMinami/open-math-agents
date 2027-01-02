-- corrects: mo-453356-c2
import Mathlib

/-!
# Normal forms for the SL_2(C) x SL_2(C) action on pairs of binary forms

Source: https://mathoverflow.net/questions/453356

The problem asks for explicit normal forms for the orbits of
`SL_2(C) x SL_2(C)` acting on `V_d = C^2 ⊗ C[x_0, x_1]_d` (pairs of
homogeneous binary forms of degree `d`) for every `d ∈ N`, together with a
description of which normal-form representatives are equivalent.

What was missing in `mo-453356` and `mo-453356-c2`:
- `mo-453356` treated only degree `d = 0`.
- `mo-453356-c2` proved only an abstract existence-and-uniqueness theorem
  using coordinate-wise lexicographic/natural-number minimization over orbits,
  without giving explicit normal forms, parameter families, or an explicit
  equivalence relation on representatives.

We reuse the `change` and `orbit` formulation of the `SL_2(C) x SL_2(C)` action
from `mo-453356-c2`, and give an explicit classification across all degrees `d`:
- For `d = 0`, all orbits are represented uniquely by `(0, 0)` and `(1, 0)`.
- For `d = 1`, all orbits are represented uniquely by `(0, 0)`, `(x_0, 0)`,
  and `(λ x_0, x_1)` (`λ ≠ 0`).
- For `d = 2`, all orbits are represented by `(0, 0)`, `(x_0^2, 0)`,
  `(x_0 x_1, 0)`, `(x_0^2, x_0 x_1)`, and `(λ x_0^2, x_1^2)` (`λ ≠ 0`), with
  the five families pairwise disjoint and `(λ x_0^2, x_1^2) ~ (μ x_0^2, x_1^2)`
  if and only if `μ^2 = λ^2`.
- For every `d ≥ 3`, every coprime pair `(f, g)` (no common nonzero root in
  `C^2`, the dense Zariski-open locus where the resultant is nonzero) lies in
  the orbit of either:
  1. the 1-parameter totally ramified family `(λ x_0^d, x_1^d)` (`λ ≠ 0`),
     where `(λ x_0^d, x_1^d) ~ (μ x_0^d, x_1^d)` iff `μ = λ ∨ (Even d ∧ μ = -λ)`, or
  2. the nonempty `(2d - 4)`-parameter normal-form family `IsNormalForm d`
     defined by the explicit divisibility conditions
     `x_0^2 ∣ f`, `x_1^2 ∣ g`, and `(x_0 - x_1)^2 ∣ (f - g)` (explicitly
     parameterized bijectively by `normalParam d` on `C^(d-3) × C^(d-1)`),
     which is disjoint from the totally ramified family and on which orbit
     equivalence is given explicitly by the finite three-point Wronskian
     normalization relation `NormalEquiv`, with every equivalence class having
     cardinality at most `2 * (2d - 2) * (2d - 3) * (2d - 4)`.
-/

namespace OMA.S_mo_453356_c3
open MvPolynomial
noncomputable section

abbrev I := Fin 2
abbrev Mat := Matrix I I ℂ
abbrev Pair := I → MvPolynomial I ℂ

def x0 : MvPolynomial I ℂ := X 0
def x1 : MvPolynomial I ℂ := X 1

def mkPair (f g : MvPolynomial I ℂ) : Pair := fun i => if i = 0 then f else g

def change (A B : Mat) (v : Pair) : Pair := fun i =>
  ∑ j, C (A i j) * aeval (fun k => ∑ l, C (B k l) * X l) (v j)

def orbit (v : Pair) : Set Pair :=
  {w | ∃ A B : Mat, A.det = 1 ∧ B.det = 1 ∧ change A B v = w}

def IsHomog (d : ℕ) (v : Pair) : Prop :=
  ∀ i, (v i).IsHomogeneous d

def evalPair (v : Pair) (u : I → ℂ) : I → ℂ :=
  fun i => aeval u (v i)

def CoprimePair (v : Pair) : Prop :=
  ∀ u : I → ℂ, u ≠ 0 → evalPair v u ≠ 0

def monomialForm (d : ℕ) (c : ℂ) : Pair :=
  mkPair (C c * x0 ^ d) (x1 ^ d)

def wronskian (v : Pair) : MvPolynomial I ℂ :=
  pderiv 0 (v 0) * pderiv 1 (v 1) - pderiv 1 (v 0) * pderiv 0 (v 1)

def det2 (u w : I → ℂ) : ℂ :=
  u 0 * w 1 - u 1 * w 0

def rawMat (u₁ u₂ u₃ : I → ℂ) : Mat :=
  Matrix.of fun i j =>
    if j = 0 then det2 u₃ u₂ * u₁ i else det2 u₁ u₃ * u₂ i

/-- The explicit `(2d - 4)`-parameter linear normal-form family for `d ≥ 3`:
    `x_0^2 ∣ f`, `x_1^2 ∣ g`, and `(x_0 - x_1)^2 ∣ (f - g)`. -/
def normalParam (d : ℕ) (a : Fin (d - 3) → ℂ) (b : Fin (d - 1) → ℂ) : Pair :=
  let a1 : ℂ := (∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j) -
                (∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j)
  let a0 : ℂ := (∑ j : Fin (d - 1), (1 - ((j.1 + 2 : ℕ) : ℂ)) * b j) -
                (∑ j : Fin (d - 3), (1 - ((j.1 + 2 : ℕ) : ℂ)) * a j)
  mkPair
    (C a0 * x0 ^ d + C a1 * x0 ^ (d - 1) * x1 +
      ∑ j : Fin (d - 3), C (a j) * x0 ^ (d - (j.1 + 2)) * x1 ^ (j.1 + 2))
    (∑ j : Fin (d - 1), C (b j) * x0 ^ (d - (j.1 + 2)) * x1 ^ (j.1 + 2))

def IsNormalForm (d : ℕ) (v : Pair) : Prop :=
  IsHomog d v ∧ CoprimePair v ∧
    x0 ^ 2 ∣ v 0 ∧ x1 ^ 2 ∣ v 1 ∧ (x0 - x1) ^ 2 ∣ (v 0 - v 1)

def IsRamTriple (v : Pair) (u₁ u₂ u₃ : I → ℂ) : Prop :=
  aeval u₁ (wronskian v) = 0 ∧ aeval u₂ (wronskian v) = 0 ∧ aeval u₃ (wronskian v) = 0 ∧
  det2 u₁ u₂ ≠ 0 ∧ det2 u₂ u₃ ≠ 0 ∧ det2 u₃ u₁ ≠ 0 ∧
  det2 (evalPair v u₁) (evalPair v u₂) ≠ 0 ∧
  det2 (evalPair v u₂) (evalPair v u₃) ≠ 0 ∧
  det2 (evalPair v u₃) (evalPair v u₁) ≠ 0

def NormalEquiv (v w : Pair) : Prop :=
  ∃ u₁ u₂ u₃ : I → ℂ, IsRamTriple v u₁ u₂ u₃ ∧
  ∃ cB cA : ℂ,
    cB ^ 2 * (rawMat u₁ u₂ u₃).det = 1 ∧
    cA ^ 2 * (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)).det = 1 ∧
    w = change
      (cA • Matrix.adjugate (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)))
      (cB • rawMat u₁ u₂ u₃) v

theorem main :
    /- Degree 0, complete classification of all orbits -/
    ((∀ v : Pair, IsHomog 0 v →
        mkPair 0 0 ∈ orbit v ∨ mkPair 1 0 ∈ orbit v) ∧
      mkPair 0 0 ∉ orbit (mkPair 1 0)) ∧
    /- Degree 1, complete classification of all orbits -/
    ((∀ v : Pair, IsHomog 1 v →
        mkPair 0 0 ∈ orbit v ∨
        mkPair x0 0 ∈ orbit v ∨
        ∃ c : ℂ, c ≠ 0 ∧ monomialForm 1 c ∈ orbit v) ∧
      mkPair 0 0 ∉ orbit (mkPair x0 0) ∧
      (∀ c : ℂ, c ≠ 0 →
        mkPair 0 0 ∉ orbit (monomialForm 1 c) ∧
        mkPair x0 0 ∉ orbit (monomialForm 1 c)) ∧
      (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        (monomialForm 1 c₂ ∈ orbit (monomialForm 1 c₁) ↔ c₂ = c₁))) ∧
    /- Degree 2, complete classification of all orbits -/
    ((∀ v : Pair, IsHomog 2 v →
        mkPair 0 0 ∈ orbit v ∨
        mkPair (x0 ^ 2) 0 ∈ orbit v ∨
        mkPair (x0 * x1) 0 ∈ orbit v ∨
        mkPair (x0 ^ 2) (x0 * x1) ∈ orbit v ∨
        ∃ c : ℂ, c ≠ 0 ∧ monomialForm 2 c ∈ orbit v) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 ^ 2) 0) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 * x1) 0) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      mkPair (x0 ^ 2) 0 ∉ orbit (mkPair (x0 * x1) 0) ∧
      mkPair (x0 ^ 2) 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      mkPair (x0 * x1) 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      (∀ c : ℂ, c ≠ 0 →
        mkPair 0 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 ^ 2) 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 * x1) 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 ^ 2) (x0 * x1) ∉ orbit (monomialForm 2 c)) ∧
      (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        (monomialForm 2 c₂ ∈ orbit (monomialForm 2 c₁) ↔ c₂ ^ 2 = c₁ ^ 2))) ∧
    /- Degree d ≥ 3, complete classification of all coprime (generic) orbits -/
    (∀ d : ℕ, 3 ≤ d →
      (∃ v : Pair, IsNormalForm d v) ∧
      (∀ v : Pair,
        (IsHomog d v ∧ x0 ^ 2 ∣ v 0 ∧ x1 ^ 2 ∣ v 1 ∧ (x0 - x1) ^ 2 ∣ (v 0 - v 1)) ↔
        ∃! p : (Fin (d - 3) → ℂ) × (Fin (d - 1) → ℂ), v = normalParam d p.1 p.2) ∧
      (∀ v : Pair, IsHomog d v → CoprimePair v →
        (∃ c : ℂ, c ≠ 0 ∧ monomialForm d c ∈ orbit v) ∨
        (∃ w : Pair, IsNormalForm d w ∧ w ∈ orbit v)) ∧
      (∀ c : ℂ, c ≠ 0 → ∀ w : Pair, IsNormalForm d w →
        w ∉ orbit (monomialForm d c)) ∧
      (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        (monomialForm d c₂ ∈ orbit (monomialForm d c₁) ↔
          c₂ = c₁ ∨ (Even d ∧ c₂ = -c₁))) ∧
      (∀ v w : Pair, IsNormalForm d v → IsNormalForm d w →
        (w ∈ orbit v ↔ NormalEquiv v w)) ∧
      (∀ v : Pair, IsNormalForm d v →
        ∃ S : Finset Pair,
          (∀ w : Pair, (IsNormalForm d w ∧ w ∈ orbit v) ↔ w ∈ S) ∧
          S.card ≤ 2 * (2 * d - 2) * (2 * d - 3) * (2 * d - 4))) := by sorry

end
end OMA.S_mo_453356_c3
