-- corrects: mo-66493
import Mathlib

/-!
Anadim, https://mathoverflow.net/questions/66493 (CC BY-SA 3.0).
Adapted from mo-66493 by @connoranderson.
Use any presentation of the indicated finite extension with its elements
listed in representation order. Scan for the first power basis by testing
all coefficient vectors. The algorithm needs neither R nor the root order m.
Over a finite field all nonzero entries are roots of unity.
-/

namespace OMA.S_mo_66493_c2

def twisted {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K]
    (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => algebraMap F K (R i j) * (x j)^(d i)

def passes (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {K : Type} [Field K] [DecidableEq K] [Algebra F K] (N : ℕ) (t : K) : Bool :=
  decide (∀ c : Fin N → F, (∑ i, c i • t ^ i.val) = 0 → ∀ i, c i = 0)

def points (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    {n : ℕ} (d : Fin n → ℕ) (elements : List K) : Option (Fin n → K) :=
  (elements.find? (passes F ((∑ i, d i ^ 2) + 1))).map (fun t j => t ^ d j)

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (d : Fin n → ℕ),
      (Function.Injective d →
        (∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
          Module.finrank F K = (∑ i, d i ^ 2) + 1) ∧
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra F K],
          Module.finrank F K = (∑ i, d i ^ 2) + 1 →
          ∀ elements : List K, (∀ t, t ∈ elements) →
          ∃ x, points F d elements = some x ∧
            ∀ R : Matrix (Fin n) (Fin n) F, (∀ i j, R i j ≠ 0) →
              (twisted d R x).det ≠ 0) ∧
      (¬ Function.Injective d → ∀ (K : Type) [Field K] [Algebra F K] (x : Fin n → K),
        (twisted d (fun _ _ => (1:F)) x).det = 0) := by sorry

end OMA.S_mo_66493_c2
