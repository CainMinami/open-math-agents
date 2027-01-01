-- corrects: mo-172624
import Mathlib

/-!
Computing tangent spaces of resolutions to Slodowy slices
https://mathoverflow.net/questions/172624

Work in any ordered basis adapted to the given complete flag. Thus V_i is the
span of the first i vectors and its nilradical has one coordinate per i < j.
The opposite big cell gives a choice of splitting, essential away from the
zero section. The dual basis gives the transposed matrix units under trace.
-/
namespace OMA.S_mo_172624_c2
noncomputable section

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Root (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Rad (n : ℕ) (R : Type) := Root n → R
abbrev Ambient (n : ℕ) := Module.Dual ℂ (Rad n ℂ) × Rad n ℂ
abbrev D := DualNumber ℂ

variable {n : ℕ}

def upper {R : Type} [Zero R] (a : Rad n R) : Mat n R :=
  Matrix.of fun i j => if h : i < j then a ⟨(i,j), h⟩ else 0

def coords (n : ℕ) : Module.Dual ℂ (Rad n ℂ) ≃ₗ[ℂ] Rad n ℂ :=
  (Pi.basisFun ℂ (Root n)).toDualEquiv.symm

def triple (e h f : Mat n ℂ) : Prop :=
  IsNilpotent e ∧ e.trace = 0 ∧ h.trace = 0 ∧ f.trace = 0 ∧
  h * e - e * h = 2 • e ∧ h * f - f * h = -(2 • f) ∧ e * f - f * e = h

/-- Polynomial equations on the opposite cell over a commutative ring.
The columns of g give the moving flag. X lowers it exactly when its matrix
in this frame is strictly upper triangular, which already forces nilpotence.
For the chosen triple the slice equation is [X,f] = h in sl_n. -/
def chart {R : Type} [CommRing R] (h f : Mat n R) (a b : Rad n R) (X : Mat n R) : Prop :=
  let g := 1 + (upper a).transpose
  X * g = g * upper b ∧ X.trace = 0 ∧ X * f = f * X + h

def jet (x v : Mat n ℂ) : Mat n D :=
  Matrix.of fun i j => (⟨x i j, v i j⟩ : D)

def radJet (x v : Rad n ℂ) : Rad n D := fun i => ⟨x i, v i⟩

/-- Zariski tangent via the fibre of reduction from dual numbers, projected
to the two Springer chart coordinates. The graph variable X is eliminated. -/
def tangent (h f : Mat n ℂ) (x : Rad n ℂ) : Set (Ambient n) :=
  {p | ∃ v : Mat n ℂ, chart (jet h 0) (jet f 0)
    (radJet 0 (coords n p.1)) (radJet x p.2) (jet (upper x) v)}

def velocity (x : Rad n ℂ) (p : Ambient n) : Mat n ℂ :=
  let u := (upper (coords n p.1)).transpose
  u * upper x - upper x * u + upper p.2

theorem main : ∀ {n : ℕ} (e h f : Mat n ℂ) (x : Rad n ℂ),
    triple e h f → (upper x - e) * f = f * (upper x - e) →
    ∃ L : Ambient n →ₗ[ℂ] Mat n ℂ,
      (∀ p, L p = velocity x p * f - f * velocity x p) ∧
      tangent h f x = (LinearMap.ker L : Set (Ambient n)) := by sorry

end
end OMA.S_mo_172624_c2
