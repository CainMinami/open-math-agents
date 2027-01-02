-- corrects: mo-109237
import Mathlib

/-!
# A finite feasibility criterion for non-vanishing magnetic helicity density

For a smooth potential on a connected open set, B = curl A represents dA.
The criterion uses only values of A and B and finite systems of inequalities.
Fix pointwise bounds for jets, positive helicity margins and local radii for
first-order Taylor estimates at every order. An obstruction is that for every
such choice some finite system is infeasible. No uniform lower bound or
uniform regularity up to the boundary is required.

A word records successive coordinate derivatives, with the newest index first.
The table in a finite test is just an array of vectors with independent ball
bounds. Only finitely many entries occur in the tests, and unused entries can
be zero. Tables for different finite families need not agree.
-/

namespace OMA.S_mo_109237_c2

open scoped ContDiff
open Metric
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Word := List (Fin 3)
abbrev Table := Word → V → V

def basisVec (i : Fin 3) : V := Pi.single i 1

def curl (A : V → V) (x : V) : V :=
  let L := fderiv ℝ A x
  ![L (basisVec 1) 2 - L (basisVec 2) 1,
    L (basisVec 2) 0 - L (basisVec 0) 2,
    L (basisVec 0) 1 - L (basisVec 1) 0]

def density (A : V → V) (x v : V) : ℝ :=
  ∑ i, (A x i + v i) * curl A x i

abbrev Pos := {r : ℝ // 0 < r}
abbrev Test (D : Set V) := D × D × Word × Pos

def passes {D : Set V} (A : V → V) (m : D → Pos) (δ : Word → D → Pos → Pos)
    (t : Test D) (J : Table) : Prop :=
  let x := t.1
  let y := t.2.1
  let w := t.2.2.1
  let ε := t.2.2.2
  (m x).val ≤ |density A x (J [] x)| ∧
  (∀ i j : Fin 3, J [i] x j = J [j] x i) ∧
  (dist (y : V) x < (δ w x ε).val →
    ‖J w y - J w x - ∑ i : Fin 3, ((y : V) - (x : V)) i • J (i :: w) x‖ ≤
      ε.val * ‖(y : V) - (x : V)‖)

def finiteCriterion (D : Set V) (A : V → V) : Prop :=
  ∃ (R : Word → V → ℝ) (m : D → Pos) (δ : Word → D → Pos → Pos),
    (∀ w x, 0 ≤ R w x) ∧
    ∀ F : Finset (Test D), ∃ J : Table,
      (∀ w x, J w x ∈ closedBall (0 : V) (R w x)) ∧
      ∀ t ∈ F, passes A m δ t J

theorem main : ∀ (D : Set V) (A : V → V), IsOpen D → IsConnected D →
    ContDiffOn ℝ ∞ A D → (∀ x ∈ D, curl A x ≠ 0) →
    ((∃ s : V → V, ContDiffOn ℝ ∞ s D ∧
      (∀ x ∈ D, ∀ i j, fderiv ℝ s x (basisVec i) j = fderiv ℝ s x (basisVec j) i) ∧
      ∀ x ∈ D, density A x (s x) ≠ 0) ↔ finiteCriterion D A) := by sorry

end
end OMA.S_mo_109237_c2
