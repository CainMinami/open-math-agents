-- corrects: mo-207083
import Mathlib

/-!
https://mathoverflow.net/questions/207083
The author leaves the meaning of canonical open. Here the coordinates and
the given order of labels fix all choices. Take a centre in each old cell
by successive coordinate selection. Transport the centres together by the
least positive integer divisor fitting them about an interior point of X. For a
thin X use the first separating linear projection and map it into a chord.
Take Euclidean Voronoi cells in X, breaking ties by the smaller index.
-/
namespace OMA.S_mo_207083_c2
open Set
noncomputable section

abbrev Plane := Fin 2 → ℝ

open Classical in
def mid (s : Set ℝ) : ℝ :=
  if BddBelow s then
    if BddAbove s then (sInf s + sSup s) / 2 else sInf s + 1
  else if BddAbove s then sSup s - 1 else 0

def centre (S : Set Plane) : Plane :=
  let u := mid ((fun x : Plane => x 0) '' S)
  ![u, mid {v | ![u, v] ∈ S}]

open Classical in
def anchor (X : Set Plane) : Plane :=
  if (interior X).Nonempty then centre (interior X) else centre X

open Classical in
def tip (X : Set Plane) : Plane :=
  let a := anchor X
  let j : Fin 2 := if ∃ x ∈ X, x 0 ≠ a 0 then 0 else 1
  if ∃ x ∈ X, a j < x j then centre {x ∈ X | a j < x j}
  else centre {x ∈ X | x j < a j}

def proj (k : ℕ) (x : Plane) : ℝ := x 0 + k * x 1

def shrink (a : Plane) (k : ℕ) (x : Plane) : Plane :=
  a + ((k : ℝ) + 1)⁻¹ • (x - a)

def param (r : ℝ) : ℝ := Real.arctan r / Real.pi + 1/2

open Classical in
def transport (X : Set Plane) {n : ℕ} (p : Fin n → Plane) : Fin n → Plane :=
  let a := anchor X
  if (interior X).Nonempty then
    let k := sInf {k : ℕ | ∀ i, shrink a k (p i) ∈ X}
    fun i => shrink a k (p i)
  else
    let k := sInf {k : ℕ | Function.Injective (proj k ∘ p)}
    fun i => (1 - param (proj k (p i))) • a + param (proj k (p i)) • tip X

def sqDist (x y : Plane) := (x 0 - y 0)^2 + (x 1 - y 1)^2

def cell (X : Set Plane) {n : ℕ} (q : Fin n → Plane) (i : Fin n) : Set Plane :=
  {x ∈ X | ∀ j, sqDist x (q i) < sqDist x (q j) ∨
    (sqDist x (q i) = sqDist x (q j) ∧ i ≤ j)}

theorem main :
    ∀ (n : ℕ) (X Y : Set Plane) (P : Fin n → Set Plane),
      X.Infinite → Convex ℝ X → Convex ℝ Y → X ⊆ Y →
      (∀ i, (P i).Nonempty ∧ Convex ℝ (P i)) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      (⋃ i, P i) = Y →
      ∀ p : Fin n → Plane, p = centre ∘ P →
      ∀ q : Fin n → Plane, q = transport X p →
      (∀ i, p i ∈ P i ∧ q i ∈ cell X q i ∧ Convex ℝ (cell X q i)) ∧
      Pairwise (fun i j => Disjoint (cell X q i) (cell X q j)) ∧
      (⋃ i, cell X q i) = X := by sorry

end
end OMA.S_mo_207083_c2
