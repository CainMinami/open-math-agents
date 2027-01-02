-- corrects: mo-159779
import Mathlib

/-!
# Separating the spectrum of a conjugate block matrix
MathOverflow 159779. We allow scalar polynomial root finding. The construction
uses only order-n determinants and inverses to specify a monic polynomial
(by its values away from the diagonal entries). Sort its real roots with
multiplicity and put the two halves on diagonals. No eigendata of the
order-2n matrix enter the defining condition. Uniqueness ensures that
eigenvalues at excluded points are recovered too.
-/

namespace OMA.S_mo_159779_c2
open Matrix Polynomial
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def A {n : ℕ} (a : Fin n → ℝ) : Mat n := diagonal fun i => (a i : ℂ)

def J {n : ℕ} (a : Fin n → ℝ) (B : Mat n) :=
  fromBlocks (A a) B (B.map star) (A a)

def upper {n : ℕ} (f : Fin (n+n) → ℝ) : Mat n :=
  diagonal fun i => (f (Fin.castAdd n i) : ℂ)

def lower {n : ℕ} (f : Fin (n+n) → ℝ) : Mat n :=
  diagonal fun i => (f (Fin.natAdd n i) : ℂ)

def separates {n : ℕ} (a : Fin n → ℝ) (B : Mat n) (f : Fin (n+n) → ℝ) : Prop :=
  Antitone f ∧ ∀ z : ℂ, let D := Matrix.scalar (Fin n) z - A a
    D.det ≠ 0 → ((upper f).charpoly * (lower f).charpoly).eval z =
      D.det * (D - B.map star * D⁻¹ * B).det

def spectrumList {n : ℕ} (a : Fin n → ℝ) (B : Mat n) :=
  ((J a B).charpoly.roots.map Complex.re).sort (· ≥ ·)

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ) (B : Mat n), B.IsSymm →
    (∃! f, separates a B f) ∧
    ∀ f, separates a B f →
      (J a B).charpoly = (upper f).charpoly * (lower f).charpoly ∧
      spectrumList a B = List.ofFn f ∧
      (((spectrumList a B).filter (fun x => decide (0 < x))).length = n ∧
       ((spectrumList a B).filter (fun x => decide (x < 0))).length = n ↔
       (∀ i, 0 < ((upper f) i i).re) ∧ (∀ i, ((lower f) i i).re < 0)) := by
  sorry

end
end OMA.S_mo_159779_c2
