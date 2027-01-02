-- corrects: arxiv-2606.15699
import Mathlib

/-!
# Almost rational Finsler metrics that are dually flat and projectively flat

Source: https://arxiv.org/abs/2606.15699 (version 1), end of the Introduction, Conjecture: "Let F be
a non-Riemannian AR-Finsler metric on a smooth manifold M. If F is both locally dually flat and
locally projectively flat, then F is locally Minkowskian."

**What was wrong.** The dimension 1 was allowed. There every Finsler metric is almost rational and
the flatness conditions are easy to satisfy, so a metric with F(x, y) ≠ F(x, -y) gave a
counterexample that has nothing to do with the conjecture.

**What changed.** The dimension is at least 2. "Non-Riemannian" is asked at every point of the
domain.

Notes.
* All the conditions are local. So the metric is given on an open set U of a vector space V of
  dimension n with linear coordinates c.
* If F is non-Riemannian only at some points, then these points form an open set, and the statement
  applies to this set. If U is not connected, the weaker condition "not Riemannian on the whole of
  U" has counterexamples that are not meant: a curved Riemannian metric on one component and a
  Minkowski norm on another. If U is connected, nothing is lost: by the statement, F has curvature 0
  and is a Berwald metric where it is non-Riemannian. Where it is Riemannian and projectively flat,
  its curvature is locally constant, so it is 0 by continuity.
* Almost rational (AR) means g_ij(x, y) = η(x, y) a_ij(x, y) with a positive smooth function η, and
  a_ij rational in y.
* Dual flatness and projective flatness are the equations (5) and (24) of the source, each in its
  own coordinates.
* The metric is positively homogeneous in y, and F(x, -y) may differ from F(x, y).
-/

open Set
open scoped BigOperators ContDiff Topology

namespace OMA.S_arxiv_2606_15699_c2

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Linear coordinates on V. -/
abbrev Coords (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V ≃L[ℝ] (Fin n → ℝ)

/-- The i-th vector of the basis that belongs to the coordinates. -/
noncomputable def axis (c : Coords V n) (i : Fin n) : V :=
  c.symm (Pi.single i 1)

/-- The derivative of F with respect to x^i. -/
noncomputable def baseDeriv (c : Coords V n) (F : V → V → ℝ) (i : Fin n)
    (x y : V) : ℝ :=
  deriv (fun t : ℝ => F (x + t • axis c i) y) 0

/-- The derivative of F with respect to y^i. -/
noncomputable def fibreDeriv (c : Coords V n) (F : V → V → ℝ) (i : Fin n)
    (x y : V) : ℝ :=
  deriv (fun t : ℝ => F x (y + t • axis c i)) 0

/-- The fundamental tensor g_ij = (1/2) ∂²(F²)/∂y^i∂y^j. -/
noncomputable def fundamental (c : Coords V n) (F : V → V → ℝ)
    (x y : V) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / 2 *
    fibreDeriv c (fibreDeriv c (fun a b => F a b ^ 2) i) j x y

/-- Symmetric positive definite matrices. -/
def PositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧
    ∀ z : Fin n → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, z i * A i j * z j

/-- The tangent bundle over U without the zero section. -/
def slit (U : Set V) : Set (V × V) := {z | z.1 ∈ U ∧ z.2 ≠ 0}

/-- Finsler metrics on U. -/
def Finsler (c : Coords V n) (U : Set V) (F : V → V → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : V × V => F z.1 z.2) (slit U) ∧
    (∀ x ∈ U, F x 0 = 0 ∧ ∀ y ≠ 0, 0 < F x y) ∧
    (∀ x ∈ U, ∀ y : V, ∀ t : ℝ, 0 < t → F x (t • y) = t * F x y) ∧
    ∀ x ∈ U, ∀ y ≠ 0, PositiveMatrix (fundamental c F x y)

/-- Almost rational metrics (Definition 2.2 of the source): g_ij = η a_ij with η positive and
smooth, and a_ij rational in y. -/
def AlmostRational (c : Coords V n) (U : Set V) (F : V → V → ℝ) : Prop :=
  ∃ η : V → V → ℝ, ∃ A : V → V → Matrix (Fin n) (Fin n) ℝ,
    ContDiffOn ℝ ∞ (fun z : V × V => η z.1 z.2) (slit U) ∧
    (∀ x ∈ U, ∀ y ≠ 0, 0 < η x y ∧ PositiveMatrix (A x y) ∧
      fundamental c F x y = η x y • A x y) ∧
    (∀ x ∈ U, ∀ y ≠ 0, ∀ t : ℝ, 0 < t →
      η x (t • y) = η x y ∧ A x (t • y) = A x y) ∧
    ∀ x ∈ U, ∀ i j, ∃ p q : MvPolynomial (Fin n) ℝ, ∀ y ≠ 0,
      MvPolynomial.eval (c y) q ≠ 0 ∧
      A x y i j = MvPolynomial.eval (c y) p / MvPolynomial.eval (c y) q

/-- F is Riemannian at the point x: F(x, ·)² is a positive definite quadratic form. -/
def RiemannianAt (c : Coords V n) (F : V → V → ℝ) (x : V) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, PositiveMatrix A ∧
    ∀ y : V, F x y ^ 2 = ∑ i, ∑ j, c y i * A i j * c y j

/-- A change of coordinates between open subsets of V. -/
structure Chart (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  source : Set V
  target : Set V
  forward : V → V
  backward : V → V
  sourceOpen : IsOpen source
  targetOpen : IsOpen target
  forwardMaps : MapsTo forward source target
  backwardMaps : MapsTo backward target source
  leftInverse : LeftInvOn backward forward source
  rightInverse : RightInvOn backward forward target
  forwardSmooth : ContDiffOn ℝ ∞ forward source
  backwardSmooth : ContDiffOn ℝ ∞ backward target

/-- F in the new coordinates. -/
noncomputable def express (φ : Chart V) (F : V → V → ℝ) (x y : V) : ℝ :=
  F (φ.backward x) (fderiv ℝ φ.backward x y)

/-- Around each point there are coordinates with Σ_i (F^r)_{x^i y^j} y^i = r (F^r)_{x^j}. For
r = 2 this is local dual flatness, and for r = 1 local projective flatness. -/
def CoordinateFlat (c : Coords V n) (U : Set V) (F : V → V → ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ U, ∃ φ : Chart V, x ∈ φ.source ∧ φ.source ⊆ U ∧
    ∀ a ∈ φ.target, ∀ b ≠ 0, ∀ j,
      (∑ i, fibreDeriv c
        (baseDeriv c (fun s w => express φ F s w ^ r) i) j a b * c b i) =
      (r : ℝ) * baseDeriv c (fun s w => express φ F s w ^ r) j a b

/-- Around each point there are coordinates in which F does not depend on x. -/
def LocallyMinkowskian (U : Set V) (F : V → V → ℝ) : Prop :=
  ∀ x ∈ U, ∃ φ : Chart V, x ∈ φ.source ∧ φ.source ⊆ U ∧
    ∃ N : V → ℝ, N 0 = 0 ∧
      (∀ y : V, ∀ t : ℝ, 0 < t → N (t • y) = t * N y) ∧
      ∀ a ∈ φ.source, ∀ y : V, F a y = N (fderiv ℝ φ.forward a y)

/-- An almost rational Finsler metric that is non-Riemannian, locally dually flat and locally
projectively flat is locally Minkowskian. -/
theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ), 2 ≤ n → ∀ (c : Coords V n) (U : Set V), IsOpen U →
    ∀ F : V → V → ℝ, Finsler c U F → AlmostRational c U F →
      (∀ x ∈ U, ¬ RiemannianAt c F x) → CoordinateFlat c U F 2 → CoordinateFlat c U F 1 →
      LocallyMinkowskian U F := by
  sorry

end OMA.S_arxiv_2606_15699_c2
