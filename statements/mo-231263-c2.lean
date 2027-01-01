-- corrects: mo-231263
import Mathlib

/-!
MathOverflow 231263, A representation similar to coadjoint representation?
https://mathoverflow.net/questions/231263

The complement is the standard vector representation, equivalently the
isotropy representation of SO(d+1)/SO(d). See Bettiol, Riemannian Geometry,
Lecture 27, https://www.lehman.edu/faculty/rbettiol/gc_teaching/2024math71000/Lectures4.pdf
and https://www.maths.usyd.edu.au/PMH7/r/rg_emma_handout18.pdf (sphere quotient).
The block calculations are retained from mo-231263.

For the orbit question put d = n+1. At the last unit vector of the sphere
SO(n+1)/SO(n), the tangent coordinates are the first n entries of the last
column of an infinitesimal rotation. The same stabilizer occurs at every
positive radius. Every invariant bilinear form satisfying the infinitesimal
isotropy equation and alternation vanishes there. Moreover no covector has
the required coadjoint stabilizer. The KKS pairing λ([X,Y]) would have to
have radical exactly the pole stabilizer to descend nondegenerately.
Thus direct equivariant Kirillov quantization fails before integrality or
polarization enters. This makes no claim about other quantization schemes.
See Meinrenken, Symplectic Geometry, Thm 7.25,
https://www.math.toronto.edu/~mein/teaching/LectureNotes/symplectic.pdf
and Kirillov, Lectures on the Orbit Method, Ch. 3 §1.
-/
namespace OMA.S_mo_231263_c2

def off {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol Unit v) (-Matrix.replicateRow Unit v) 0

def block {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks A 0 0 (t • 1 : Matrix Unit Unit ℝ)

def Standard : Prop := ∀ d : ℕ,
    Function.Injective (@off d) ∧
    (∀ (v w : Fin d → ℝ) (c : ℝ), off (v + c • w) = off v + c • off w) ∧
    (∀ X : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      (∃ v, off v = X) ↔
      X.transpose = -X ∧ (∀ i j, X (.inl i) (.inl j) = 0) ∧
        X (.inr ()) (.inr ()) = 0) ∧
    (∀ (A : Matrix (Fin d) (Fin d) ℝ), A.transpose = -A →
      ∀ v, block A 0 * off v - off v * block A 0 = off (A.mulVec v)) ∧
    (∀ (Q : Matrix (Fin d) (Fin d) ℝ),
      Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ →
      ∀ v, block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v))

abbrev Ambient (n : ℕ) := Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ

def velocity {n : ℕ} (X : Ambient n) : Fin n → ℝ :=
  fun i => X (.inl i) (.inr ())

/-- Linear functionals on skew matrices can be extended to all matrices.
Only their restrictions to skew commutators enter this criterion. -/
def HasOrbitCovector (n : ℕ) (r : ℝ) : Prop :=
  ∃ μ : Ambient n →ₗ[ℝ] ℝ, ∀ X : Ambient n, X.transpose = -X →
    (X.mulVec (Pi.single (.inr ()) r) = 0 ↔
      ∀ Y : Ambient n, Y.transpose = -Y → μ (X * Y - Y * X) = 0)

theorem main : Standard ∧ ∀ n : ℕ, 3 ≤ n →
    (∀ ω : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ v, ω v v = 0) →
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
        ∀ v w, ω (A.mulVec v) w + ω v (A.mulVec w) = 0) → ω = 0) ∧
    ∀ r : ℝ, 0 < r → ¬ HasOrbitCovector n r := by sorry

end OMA.S_mo_231263_c2
