-- corrects: arxiv-2006.11688
import Mathlib

/-!
Orbit and orbit closure containments for cubic surfaces, https://arxiv.org/abs/2006.11688
(Eunice Sukarto). Credit: @pankajarm

A partial answer: a chain of orbit closures, strict at its two lower steps, among four reducible cubic surfaces with
infinitely many singular points, namely three general planes `xyz`, three planes through a line
`xy(x+y)`, a double plane with a plane `x²y`, and a triple plane `x³`. `main` proves that each of
`x³, x²y, xy(x+y)` lies in the `GL₄(ℂ)`-orbit closure of the next one, and that `x²y` is not in the
orbit closure of `x³` and `xy(x+y)` is not in the orbit closure of `x²y`. Whether `xyz` lies in the
orbit closure of `xy(x+y)`, and all other pairs of normal forms of the paper, are not covered.
A cubic form is modelled as a function `ℂ⁴ → ℂ`, `g` acts by `f ↦ f ∘ g`, and the closure is taken in
the topology of pointwise convergence, which on cubic forms is the classical topology.
-/

namespace OMA.S_arxiv_2006_11688_c2

/-- Functions on `ℂ⁴`, with the topology of pointwise convergence. -/
abbrev Form : Type := (Fin 4 → ℂ) → ℂ

/-- The orbit of `f` under invertible linear changes of coordinates. -/
def orbit (f : Form) : Set Form :=
  {h | ∃ g : Matrix (Fin 4) (Fin 4) ℂ, g.det ≠ 0 ∧ h = fun v => f (g.mulVec v)}

/-- Triple plane `x³`. -/
def triplePlane : Form := fun v => v 0 ^ 3
/-- Double plane and a plane, `x²y`. -/
def doublePlane : Form := fun v => v 0 ^ 2 * v 1
/-- Three planes through a line, `xy(x+y)`. -/
def pencil : Form := fun v => v 0 * v 1 * (v 0 + v 1)
/-- Three planes in general position, `xyz`. -/
def triangle : Form := fun v => v 0 * v 1 * v 2

/-- A strict chain of orbit closures `x³ < x²y < xy(x+y)`, topped by `xyz`. -/
theorem main :
    triplePlane ∈ closure (orbit doublePlane) ∧
    doublePlane ∈ closure (orbit pencil) ∧
    pencil ∈ closure (orbit triangle) ∧
    doublePlane ∉ closure (orbit triplePlane) ∧
    pencil ∉ closure (orbit doublePlane) := by
  sorry

end OMA.S_arxiv_2006_11688_c2
