-- corrects: mo-321191
import Mathlib

namespace OMA.S_mo_321191_c2

open Module

/-- A linear equivalence with the dual that intertwines both regular actions. -/
def IsSymmetric (K B : Type*) [Field K] [Ring B] [Algebra K B] : Prop :=
  ∃ e : B ≃ₗ[K] Dual K B, ∀ a x b y : B, e (a * x * b) y = e x (b * y * a)

/-- The tensor algebra in coordinates indexed by the chosen degree-one generators. -/
abbrev Words (K I : Type*) [Field K] := MonoidAlgebra K (FreeMonoid I)

noncomputable def wordBasis (K I : Type*) [Field K] :
    Basis (FreeMonoid I) K (Words K I) := MonoidAlgebra.basis _ _

/-- Frobenius form, expressed via the right regular module. -/
def FrobeniusForm (K B : Type*) [Field K] [Ring B] [Algebra K B] : Prop :=
  ∃ e : B ≃ₗ[K] Dual K B, ∀ x y, e x y = e 1 (x * y)

variable {K I A : Type*} [Field K] [Fintype I] [Ring A] [Algebra K A]

/-- For degree-one generators X, the transpose of multiplication spans the
orthogonal complement of the quadratic relations. -/
noncomputable def dualIdeal (K : Type*) [Field K] [Algebra K A] (X : I → A) :
    TwoSidedIdeal (Words K I) :=
  TwoSidedIdeal.span {p | ∃ f : Dual K A, p = ∑ ij : I × I,
    f (X ij.1 * X ij.2) • wordBasis K I (FreeMonoid.of ij.1 * FreeMonoid.of ij.2)}

abbrev QuadraticDual (K : Type*) [Field K] [Algebra K A] (X : I → A) :=
  (dualIdeal K X).ringCon.Quotient

/-- Coordinates of a degree d Koszul tensor. Multiplication in A kills
each adjacent pair of slots with all other indices fixed. -/
def KoszulTensor (X : I → A) (d : ℕ) (t : FreeMonoid I → K) : Prop :=
  (∀ w, w.length ≠ d → t w = 0) ∧
  ∀ u v : FreeMonoid I, ∑ ij : I × I,
    t (u * (FreeMonoid.of ij.1 * FreeMonoid.of ij.2) * v) • (X ij.1 * X ij.2) = 0

def TopDegree (K : Type*) [Field K] [Algebra K A] (X : I → A) (d : ℕ) : Prop :=
  (∃ t : FreeMonoid I → K, KoszulTensor X d t ∧ t ≠ 0) ∧
  ∀ m > d, ∀ t : FreeMonoid I → K, KoszulTensor X m t → t = 0

/-- Existence of an unsigned cyclic superpotential in the indicated degree. -/
def CyclicPotential (K : Type*) [Field K] [Algebra K A] (X : I → A) (d : ℕ) : Prop :=
  ∃ t : FreeMonoid I → K, KoszulTensor X d t ∧ t ≠ 0 ∧
    ∀ i w, t (FreeMonoid.of i * w) = t (w * FreeMonoid.of i)

/-- The polynomial test uses only the multiplication of linear polynomials.
The second assertion applies to arbitrary quadratic presentations with
finite Frobenius dual, including the AS-regular Koszul setting. -/
theorem main :
    (∀ (k : Type) [Field k] [CharZero k] (n : ℕ),
      (IsSymmetric k (ExteriorAlgebra k (Fin n → k)) ↔
        CyclicPotential k (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) n) ∧
      (CyclicPotential k (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k) n ↔
        n = 0 ∨ Odd n)) ∧
    (∀ (k J B : Type) [Field k] [Fintype J] [Ring B] [Algebra k B] (X : J → B)
      [FiniteDimensional k (QuadraticDual k X)], FrobeniusForm k (QuadraticDual k X) →
      (IsSymmetric k (QuadraticDual k X) ↔ ∃ d, TopDegree k X d ∧ CyclicPotential k X d)) := by sorry

end OMA.S_mo_321191_c2
