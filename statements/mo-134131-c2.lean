-- corrects: mo-134131
import Mathlib

/-!
# Rational points with small denominator in U(n)
https://mathoverflow.net/questions/134131

We count and enumerate by extending ordered orthogonal frames in the Gaussian
integer sphere, pruning the candidate set at each step. The count recurrence
needs no storage of completed matrices. We measure one aspect of discrepancy
by the fourth determinant moment. It detects failure of Haar equidistribution
along powers of two in every positive dimension, but is not a complete test.
-/

namespace OMA.S_mo_134131_c2
open Matrix MeasureTheory
abbrev Row (n : ℕ) := Fin n → GaussianInt
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def box (d : ℕ) : Finset GaussianInt :=
  let r := (Finset.range (2*d+1)).image fun i : ℕ => (i : ℤ) - d
  (r ×ˢ r).image fun p => ⟨p.1, p.2⟩

variable {n : ℕ}
def gram (v w : Row n) : GaussianInt := ∑ j, v j * star (w j)

def sphere (n d : ℕ) : Finset (Row n) :=
  (Fintype.piFinset fun _ : Fin n => box d).filter fun v => gram v v = (d : GaussianInt)^2

def cut (S : Finset (Row n)) (v : Row n) :=
  S.filter fun w => gram v w = 0 ∧ gram w v = 0

def frames (S : Finset (Row n)) : (m : ℕ) → Finset (Fin m → Row n)
  | 0 => {Fin.elim0}
  | m+1 => S.biUnion fun v => (frames (cut S v) m).image (fun w => Fin.cons (α := fun _ => Row n) v w)

def count (S : Finset (Row n)) : ℕ → ℕ
  | 0 => 1
  | m+1 => ∑ v ∈ S, count (cut S v) m

noncomputable def liftRows (d : ℕ) (a : Fin n → Row n) : Mat n :=
  (d : ℂ)⁻¹ • GaussianInt.toComplex.mapMatrix (Matrix.of a)

def X (n d : ℕ) : Set (Mat n) :=
  {A | A ∈ unitaryGroup (Fin n) ℂ ∧
    ∀ i j, ∃ z : GaussianInt, GaussianInt.toComplex z = (d : ℂ) * A i j}

noncomputable abbrev U (n : ℕ) := ↥(unitaryGroup (Fin n) ℂ)
noncomputable scoped instance unitaryMeasurable (n : ℕ) : MeasurableSpace (U n) := borel _
noncomputable scoped instance unitaryBorel (n : ℕ) : BorelSpace (U n) := ⟨rfl⟩

noncomputable def moment (n d : ℕ) : ℂ :=
  let F := frames (sphere n d) n
  (F.card : ℂ)⁻¹ * ∑ a ∈ F, (liftRows d a).det ^ 4

theorem main : ∀ n : ℕ, 0 < n →
    (∀ d : ℕ, 0 < d →
      liftRows d '' (↑(frames (sphere n d) n) : Set (Fin n → Row n)) = X n d ∧
      Function.Injective (liftRows (n := n) d) ∧
      (X n d).ncard = count (sphere n d) n) ∧
    (∀ μ : Measure (U n), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      (∫ A : U n, (A.val.det)^4 ∂μ) = 0) ∧
    (∀ k : ℕ, moment n (2^k) = 1) := by sorry

end OMA.S_mo_134131_c2
