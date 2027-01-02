-- corrects: mo-354445
import Mathlib

/-!
MathOverflow 354445. We use the finite Δ-complex (semisimplicial set)
description of a space. Its realization glues one standard simplex per
label along the indicated faces. The face identities ensure consistent
gluing, and the open simplices give the cells for ordinary Euler characteristic.
The last alternating sum in the question need not vanish.
-/
namespace OMA.S_mo_354445_c2

def supportOf (A : Finset ℕ) := (∏ x ∈ A, x).primeFactors

def layer (n k : ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun A => (supportOf A).card = k

structure DeltaComplex (n : ℕ) where
  cells : ℕ → Finset (Finset ℕ)
  bounded : ∀ k, n < k → cells k = ∅
  face : ∀ k, Fin (k + 2) → ↥(cells (k + 1)) → ↥(cells k)
  identity : ∀ k (i j : Fin (k + 2)), i ≤ j → ∀ a : ↥(cells (k + 2)),
    face k i (face (k + 1) j.succ a) =
    face k j (face (k + 1) i.castSucc a)

def DeltaComplex.euler {n : ℕ} (X : DeltaComplex n) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ)^k * (X.cells k).card

def alternating (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ)^k * (layer n k).card

theorem main :
    (∀ n, ∃ X : DeltaComplex n, X.cells = layer n ∧
      X.euler = alternating n ∧
      ∀ k i a, supportOf (X.face k i a).val ⊆ supportOf a.val) ∧
    alternating 1 ≠ 0 := by sorry

end OMA.S_mo_354445_c2
