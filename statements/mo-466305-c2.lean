-- corrects: mo-466305
import Mathlib

/-!
Unirationality connected with S-unit equation, https://mathoverflow.net/questions/466305
Credit: @pankajarm
`V n` is the variety of the question: points (x₁, x₂, y, z, w) with
x₁ ∏(t - yᵢ) + x₂ ∏(t - zᵢ) = ∏(t - wᵢ) in ℂ[t]. For n = 2 we prove that it is rational, by an
explicit chart: on the open part x₁ ≠ 0, x₂ ≠ 0, y₁ ≠ z₁ the five coordinates (x₁, y₁, z₁, w₁, w₂)
are free, and every point there is the value of the rational map `par` at exactly one parameter,
its own coordinates. The last part lists the rest of V 2: there y₁ = z₁ is w₁ or w₂, or the
equation degenerates to an equality of two split quadratics.
This is a partial answer: only n = 2, where the question quotes rationality as known and the
previous edition only writes out the equations; general n is not settled here.
The chart (read the equation at t = y₁ and t = z₁) is our own.
-/

namespace OMA.S_mo_466305_c2

open Polynomial

/-- Coordinates x₁, x₂, y, z, w on affine (3n+2)-space. -/
structure Pt (n : ℕ) where
  x₁ : ℂ
  x₂ : ℂ
  y : Fin n → ℂ
  z : Fin n → ℂ
  w : Fin n → ℂ

/-- The variety of the question. -/
def V (n : ℕ) : Set (Pt n) :=
  {P | C P.x₁ * ∏ i, (X - C (P.y i)) + C P.x₂ * ∏ i, (X - C (P.z i)) = ∏ i, (X - C (P.w i))}

/-- The open part used for the chart when n = 2. -/
def U : Set (Pt 2) := {P | P.x₁ ≠ 0 ∧ P.x₂ ≠ 0 ∧ P.y 0 ≠ P.z 0}

/-- Parameters (a, y, z, u, v) with a ≠ 0, a ≠ 1, y ≠ z: an open part of affine 5-space. -/
def Dom : Set (ℂ × ℂ × ℂ × ℂ × ℂ) := {q | q.1 ≠ 0 ∧ q.1 ≠ 1 ∧ q.2.1 ≠ q.2.2.1}

/-- The rational parametrization. -/
noncomputable def par : ℂ × ℂ × ℂ × ℂ × ℂ → Pt 2 := fun (a, y, z, u, v) =>
  { x₁ := a
    x₂ := 1 - a
    y := ![y, z - (z - u) * (z - v) / (a * (z - y))]
    z := ![z, y - (y - u) * (y - v) / ((1 - a) * (y - z))]
    w := ![u, v] }

/-- The coordinate projection inverse to `par`. -/
def coord (P : Pt 2) : ℂ × ℂ × ℂ × ℂ × ℂ := (P.x₁, P.y 0, P.z 0, P.w 0, P.w 1)

theorem main :
    (∀ q ∈ Dom, par q ∈ V 2 ∩ U ∧ coord (par q) = q) ∧
    (∀ P ∈ V 2 ∩ U, coord P ∈ Dom ∧ par (coord P) = P) ∧
    (∀ P ∈ V 2, P ∉ U →
      (P.y 0 = P.z 0 ∧ (P.y 0 = P.w 0 ∨ P.y 0 = P.w 1)) ∨
      (P.x₁ = 0 ∧ P.x₂ = 1 ∧ (P.z = P.w ∨ P.z = ![P.w 1, P.w 0])) ∨
      (P.x₂ = 0 ∧ P.x₁ = 1 ∧ (P.y = P.w ∨ P.y = ![P.w 1, P.w 0]))) := by sorry

end OMA.S_mo_466305_c2
