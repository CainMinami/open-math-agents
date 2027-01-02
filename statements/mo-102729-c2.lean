-- corrects: mo-102729
import Mathlib

/-!
A uniform characterization on the opens of a finite type scheme over a finite field.
Degree d closed points are recognized by residue field size q^d. The Euler product
is interpreted coefficientwise, over arbitrary finite sets containing all points
of degree at most the requested precision.
-/

open AlgebraicGeometry CategoryTheory PowerSeries
noncomputable section
namespace OMA.S_mo_102729_c2

variable (S : Scheme.{0}) (q : ℕ)

abbrev Point := {x : S // IsClosed ({x} : Set S) ∧
    ∃ d : ℕ, Nat.card (S.residueField x) = q ^ (d + 1)}

variable {S q}

def deg (x : Point S q) : ℕ := x.property.2.choose + 1

def remove (U : S.Opens) (x : Point S q) : S.Opens :=
  U ⊓ ⟨{x.val}ᶜ, x.property.1.isOpen_compl⟩

def low (q : ℕ) (U : S.Opens) (n : ℕ) : Set (Point S q) :=
  {x | x.val ∈ U ∧ deg x ≤ n}

def laws (q : ℕ) (F : S.Opens → PowerSeries ℚ) : Prop :=
  (∀ U (x : Point S q), x.val ∈ U →
    F U * (1 - X ^ deg x) = F (remove U x)) ∧
  (∀ U n, low q U n = ∅ → coeff n (F U) = coeff n 1)

def productAt (t : Finset (Point S q)) : PowerSeries ℚ :=
  ∏ x ∈ t, (1 - (X : PowerSeries ℚ) ^ deg x)⁻¹

def euler (q : ℕ) (F : S.Opens → PowerSeries ℚ) : Prop :=
  ∀ U n, (low q U n).Finite ∧ ∀ t : Finset (Point S q),
    low q U n ⊆ ↑t → (∀ x ∈ t, x.val ∈ U) →
      coeff n (F U) = coeff n (productAt t)

theorem main : ∀ (k : Type) [Field k] [Finite k] (S : Scheme.{0})
    (f : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    (∃! F : S.Opens → PowerSeries ℚ, laws (Nat.card k) F) ∧
    ∀ F : S.Opens → PowerSeries ℚ, laws (Nat.card k) F ↔ euler (Nat.card k) F := by
  sorry

end OMA.S_mo_102729_c2
