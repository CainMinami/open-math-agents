-- corrects: arxiv-2304.08346
import Mathlib

/-!
A cubic rigidity invariant for minimal hypersurfaces in every dimension
https://arxiv.org/abs/2304.08346
Aaron J. Tyrrell, "A Rigidity Result for Minimal Rotation Hypersurfaces of 5D Spaces of Constant Curvature"

Question (abstract): a pointwise invariant is non-positive on minimal hypersurfaces of 5-dimensional space forms and
vanishes identically iff the hypersurface is rotational; "we conjecture that this should generalize to a similar result
in other dimensions".

Partial answer: one formula works in every hypersurface dimension n >= 3, with S the shape operator:
  cubicInv(S) = (tr S^3)^2 - ((n-2)^2 / (n(n-1))) (tr S^2)^3.
`main` proves (1) for a first fundamental form g (positive definite) and second fundamental form h (symmetric) with
S = g^(-1) h and tr S = 0: cubicInv(S) <= 0, with equality iff rank (S - c I) <= 1 for some real c, that is, at least n - 1
principal curvatures coincide; and (2) the same for C^2 minimal graphs over an open set U in R^n: cubicInv <= 0 on U, and
cubicInv = 0 on all of U iff at every point of U at least n - 1 principal curvatures coincide.
Not proved here: that the curvature condition means "rotational". The paper takes that step from do Carmo and Dajczer
(Trans. AMS 1983, Cor. 4.4), for hypersurfaces that are not totally geodesic. Part (2) treats graphs in Euclidean space
only; part (1) is pointwise and does not depend on the ambient space.
The eigenvalue inequality behind this is the classical lemma of Okumura (1974); it is not new.
The parent used a quartic invariant on lists of numbers, and for n = 3 a separate invariant built to vanish; here one
invariant covers n = 3 too and is stated for actual fundamental forms.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2304_08346_c2

open Matrix

/-- The invariant, for a shape operator `S` in hypersurface dimension `n`. -/
noncomputable def cubicInv {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (S ^ 3).trace ^ 2 - (((n : ℝ) - 2) ^ 2 / ((n : ℝ) * (n - 1))) * (S ^ 2).trace ^ 3

/-- At least `n - 1` of the principal curvatures coincide. -/
def Umbilic1 {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, (S - c • (1 : Matrix (Fin n) (Fin n) ℝ)).rank ≤ 1

/-- Partial derivative in the `i`-th coordinate. -/
noncomputable def pd {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- First fundamental form of the graph of `f` at `x`. -/
noncomputable def firstForm {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.of fun i j => pd i f x * pd j f x

/-- Second fundamental form of the graph of `f` at `x`, for the upward unit normal. -/
noncomputable def secondForm {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => pd i (pd j f) x / Real.sqrt (1 + ∑ k, pd k f x ^ 2)

/-- Shape operator of the graph of `f` at `x`. -/
noncomputable def shape {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (firstForm f x)⁻¹ * secondForm f x

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ g h : Matrix (Fin n) (Fin n) ℝ, g.PosDef → h.IsSymm → (g⁻¹ * h).trace = 0 →
      cubicInv (g⁻¹ * h) ≤ 0 ∧ (cubicInv (g⁻¹ * h) = 0 ↔ Umbilic1 (g⁻¹ * h))) ∧
    (∀ (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ), IsOpen U → ContDiffOn ℝ 2 f U →
      (∀ x ∈ U, (shape f x).trace = 0) →
      (∀ x ∈ U, cubicInv (shape f x) ≤ 0) ∧
      ((∀ x ∈ U, cubicInv (shape f x) = 0) ↔ ∀ x ∈ U, Umbilic1 (shape f x))) := by sorry

end OMA.S_arxiv_2304_08346_c2
