-- corrects: mo-39466
import Mathlib

/-!
MathOverflow 39466. Exact arithmetic model with equality and univariate complex roots.
For any active row, prescribe the other coordinates and recover the entire fiber by
one radical extraction and filtering. This reduces the grid search by one coordinate.
For finding a point without prescribed data,
run finite stages in order, stopping at a point or a polynomial identity for 1.
The two searches need no degree bound. This is a termination result, not an
efficiency estimate. The Boolean selects the torus when true.
-/
namespace OMA.S_mo_39466_c2
noncomputable section
open MvPolynomial
variable {n k : ℕ}

def solves (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ) (t : Bool) (x : Fin n → ℂ) : Prop :=
  (∀ j, ∑ i, c j i * x i ^ a j = 0) ∧ (t = true → ∀ i, x i ≠ 0)

open Classical in
def fiber (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ) (t : Bool)
    (j : Fin k) (i : Fin n) (y : Fin n → ℂ) : Finset (Fin n → ℂ) :=
  let b := -(∑ l ∈ Finset.univ.erase i, c j l * y l ^ a j) / c j i
  let p : Polynomial ℂ := Polynomial.X ^ a j - Polynomial.C b
  (p.roots.toFinset.image (Function.update y i)).filter (solves a c t)

open Classical in
def grow {R : Type} [CommRing R] (s : Finset R) : Finset R :=
  s ∪ (Finset.image₂ (· + ·) s s ∪ Finset.image₂ (· * ·) s s)

open Classical in
def polys (c : Fin k → Fin n → ℂ) : ℕ → Finset (Polynomial ℂ)
  | 0 => insert Polynomial.X (insert 0 (insert 1 (Finset.univ.image
      (fun ij : Fin k × Fin n => Polynomial.C (c ij.1 ij.2)))))
  | d+1 =>
    let s := polys c d
    grow s ∪ (s.biUnion fun p =>
      insert (Polynomial.C (-p.eval 0)) (insert (Polynomial.C (p.eval 0)⁻¹)
        (p.roots.toFinset.image Polynomial.C)))

open Classical in
def scalars (c : Fin k → Fin n → ℂ) (d : ℕ) : Finset ℂ :=
  (polys c d).image (Polynomial.eval 0)

abbrev Vars (n : ℕ) := Fin n ⊕ Fin n

def rows {R : Type} [CommRing R] (a : Fin k → ℕ) (c : Fin k → Fin n → R)
    (t : Bool) : Fin k ⊕ Fin n → MvPolynomial (Vars n) R
  | .inl j => ∑ i, C (c j i) * X (Sum.inl i) ^ a j
  | .inr i => if t then X (Sum.inl i) * X (Sum.inr i) - 1 else 0

open Classical in
def multipliers (c : Fin k → Fin n → ℂ) : ℕ → Finset (MvPolynomial (Vars n) ℂ)
  | 0 => Finset.univ.image X
  | d+1 => grow (multipliers c d) ∪ (scalars c d).image C

open Classical in
def hits (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ) (t : Bool) (d : ℕ) :=
  (Fintype.piFinset fun _ : Fin n => scalars c d).filter (solves a c t)

open Classical in
/-- Enumerate only the nonpivot coordinates. The dummy zero is overwritten even
on the torus, before any nonvanishing tests. -/
def pivotHits (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ) (t : Bool)
    (j : Fin k) (i : Fin n) (d : ℕ) :=
  (Fintype.piFinset fun l => if l = i then {0} else scalars c d).biUnion (fiber a c t j i)

def refutes (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ) (t : Bool) (d : ℕ) : Prop :=
  ∃ w ∈ Fintype.piFinset (fun _ : Fin k ⊕ Fin n => multipliers c d),
    ∑ r, w r * rows a c t r = 1

theorem main : ∀ (n k : ℕ), k ≤ n → ∀ (a : Fin k → ℕ) (c : Fin k → Fin n → ℂ)
    (t : Bool),
    (∀ j i, 0 < a j → c j i ≠ 0 →
      (∀ y x,
      x ∈ fiber a c t j i y ↔ solves a c t x ∧ ∀ l, l ≠ i → x l = y l) ∧
      (∃ d, (pivotHits a c t j i d).Nonempty ∨ refutes a c t d) ∧
      (∀ d x, x ∈ pivotHits a c t j i d → solves a c t x)) ∧
    (∃ d, (hits a c t d).Nonempty ∨ refutes a c t d) ∧
    (∀ d x, x ∈ hits a c t d → solves a c t x) ∧
    (∀ d, refutes a c t d → ¬ ∃ x, solves a c t x) := by sorry

end
end OMA.S_mo_39466_c2
