-- corrects: mo-243472
import Mathlib

/-!
# Second-order perturbations of a real rectangular SVD

https://mathoverflow.net/questions/243472

We formulate the mathematical expansion sought in the reference request.
The min(n,m) singular values must be positive and pairwise distinct.
The remaining columns in the larger orthogonal factor are included in
the expansion. We fix their rotations by setting the strictly lower
triangle of the null-space block in the initial frame to zero.
-/

namespace OMA.S_mo_243472_c2
open Filter Asymptotics

abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def IsSVD {n m : ℕ} (A : Mat n m) (U : Mat n n) (D : Mat n m) (V : Mat m m) : Prop :=
  U.transpose * U = 1 ∧ V.transpose * V = 1 ∧
  (∀ i j, i.val ≠ j.val → D i j = 0) ∧ (∀ i j, 0 ≤ D i j) ∧ A = U * D * V.transpose

def SimplePositive {n m : ℕ} (D : Mat n m) : Prop :=
  (∀ i j, i.val = j.val → 0 < D i j) ∧
  ∀ i j k l, i.val = j.val → k.val = l.val → i ≠ k → D i j ≠ D k l

open Matrix

abbrev Triple (n m : ℕ) := Mat n n × Mat m m × Mat n m

/-- One linear solve in the original singular frames. The unknowns X, Y, Z
are derivatives of the left frame, right frame and singular value matrix.
The last two conditions fix rotations in the unpaired columns. -/
def Step {n m : ℕ} (D : Mat n m) (rhs p : Triple n m) : Prop :=
  let (X, Y, Z) := p
  Xᵀ + X = rhs.1 ∧ Yᵀ + Y = rhs.2.1 ∧ X * D + Z + D * Yᵀ = rhs.2.2 ∧
  (∀ i j, i.val ≠ j.val → Z i j = 0) ∧
  (∀ i j, j < i → m ≤ j.val → X i j = 0) ∧
  (∀ i j, j < i → n ≤ j.val → Y i j = 0)

/-- Quadratic terms moved to the right hand side after two differentiations. -/
def secondRhs {n m : ℕ} (D : Mat n m) (p : Triple n m) : Triple n m :=
  let (X, Y, Z) := p
  (-(2 : ℝ) • (Xᵀ * X), -(2 : ℝ) • (Yᵀ * Y),
   -(2 : ℝ) • (X * Z + (X * D + Z) * Yᵀ))

def TaylorTwo (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContDiffAt ℝ 2 f 0 ∧ HasDerivAt f a 0 ∧ HasDerivAt (deriv f) b 0 ∧
  (fun t => f t - (f 0 + a * t + b / 2 * t^2)) =o[nhds 0] (fun t => t^2)

theorem main : ∀ (n m : ℕ) (A P : Mat n m) (U : Mat n n) (D : Mat n m) (V : Mat m m),
  IsSVD A U D V → SimplePositive D →
  ∃ (p q : Triple n m) (u : ℝ → Mat n n) (d : ℝ → Mat n m) (v : ℝ → Mat m m),
  (∀ w, Step D (0, 0, Uᵀ * P * V) w ↔ w = p) ∧
  (∀ w, Step D (secondRhs D p) w ↔ w = q) ∧
  u 0 = U ∧ d 0 = D ∧ v 0 = V ∧
  (∀ᶠ t in nhds 0, IsSVD (A + t • P) (u t) (d t) (v t)) ∧
  (∀ i j, TaylorTwo (fun t => u t i j) ((U * p.1) i j) ((U * q.1) i j)) ∧
  (∀ i j, TaylorTwo (fun t => d t i j) (p.2.2 i j) (q.2.2 i j)) ∧
  (∀ i j, TaylorTwo (fun t => v t i j) ((V * p.2.1) i j) ((V * q.2.1) i j)) := by sorry

end OMA.S_mo_243472_c2
