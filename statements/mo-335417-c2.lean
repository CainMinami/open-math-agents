-- corrects: mo-335417
import Mathlib

/-!
Complexity of existence of simple polygonalization with prescribed area?, https://mathoverflow.net/questions/335417
Credit: @pankajarm
Input: a finite set `S` of integer grid points and a rational `A`. Question of the source: deciding whether `S` is the
vertex set of a simple closed polygon of area `A`, is that still NP-complete?
`main` proves the correctness of the certificate test behind membership in NP. Simplicity is defined with the real
segments in the plane; the enclosed area is defined by the shoelace formula (that this is the area of the
interior is not proved here). (1) A cyclic order of the points gives a simple polygon if and only if it passes a test that
looks at each pair of edges once and only evaluates signs of integer expressions in the coordinates. (2) The pair
`(S, A)` is a yes-instance if and only if some cyclic order of `S` passes this test and has shoelace sum `±2A`.
This is a partial answer: the running time of the test is not formalized, and NP-hardness is not covered.
-/

namespace OMA.S_mo_335417_c2

/-- The vertex after `i` in the cyclic order. -/
def next {n : ℕ} (i : Fin n) : Fin n := finRotate n i

/-- A grid point as a point of the real plane. -/
def toPlane (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

/-- The edge of the closed polygon `p` that starts at vertex `i`. -/
def edge {n : ℕ} (p : Fin n → ℤ × ℤ) (i : Fin n) : Set (ℝ × ℝ) := segment ℝ (toPlane (p i)) (toPlane (p (next i)))

/-- The closed polygon `p` is simple: two different edges meet at most in the vertex they share. -/
def IsSimple {n : ℕ} (p : Fin n → ℤ × ℤ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ edge p i, x ∈ edge p j →
    (j = next i ∧ x = toPlane (p j)) ∨ (i = next j ∧ x = toPlane (p i))

/-- Twice the signed area (shoelace formula). -/
def shoelace {n : ℕ} (p : Fin n → ℤ × ℤ) : ℤ := ∑ i, ((p i).1 * (p (next i)).2 - (p (next i)).1 * (p i).2)

/-- `S` is the vertex set of a simple closed polygon with enclosed area `A`. -/
def HasPolygonalization (S : Finset (ℤ × ℤ)) (A : ℚ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℤ × ℤ), 3 ≤ n ∧ Function.Injective p ∧ Set.range p = S ∧ IsSimple p ∧
    A = |(shoelace p : ℚ)| / 2

/-- Orientation of the triangle `a b c`. -/
def orient (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Integer test: the segments `ab` and `cd` have a common point. -/
def Meet (a b c d : ℤ × ℤ) : Prop :=
  orient a b c * orient a b d ≤ 0 ∧ orient c d a * orient c d b ≤ 0 ∧
  min a.1 b.1 ≤ max c.1 d.1 ∧ min c.1 d.1 ≤ max a.1 b.1 ∧ min a.2 b.2 ≤ max c.2 d.2 ∧ min c.2 d.2 ≤ max a.2 b.2

/-- Integer test: the segments `ab` and `bc` overlap in more than `b`. -/
def FoldsBack (a b c : ℤ × ℤ) : Prop :=
  orient a b c = 0 ∧ 0 < (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)

/-- The integer test for a cyclic order of the points. -/
def Passes {n : ℕ} (p : Fin n → ℤ × ℤ) : Prop :=
  ∀ i j, i < j →
    if j = next i then ¬ FoldsBack (p i) (p j) (p (next j))
    else if i = next j then ¬ FoldsBack (p j) (p i) (p (next i))
    else ¬ Meet (p i) (p (next i)) (p j) (p (next j))

instance {n : ℕ} (p : Fin n → ℤ × ℤ) : Decidable (Passes p) := by
  unfold Passes FoldsBack Meet; infer_instance

/-- Search over all cyclic orders of `S` for a certificate. -/
def search (S : Finset (ℤ × ℤ)) (A : ℚ) : Bool :=
  decide (3 ≤ S.card ∧ ∃ p : Fin S.card → S, Function.Injective p ∧ Passes (fun i => (p i).1) ∧
    2 * A = |(shoelace (fun i => (p i).1) : ℚ)|)

theorem main :
    (∀ (n : ℕ) (p : Fin n → ℤ × ℤ), 3 ≤ n → Function.Injective p → (IsSimple p ↔ Passes p)) ∧
    ∀ (S : Finset (ℤ × ℤ)) (A : ℚ), HasPolygonalization S A ↔ search S A = true := by sorry

end OMA.S_mo_335417_c2
