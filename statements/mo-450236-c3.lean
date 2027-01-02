-- corrects: mo-450236-c2
import Mathlib

/-!
MathOverflow 450236 (https://mathoverflow.net/questions/450236) asks whether
there is an explicit formula, using only the six pairwise distances of an
arbitrary 4-element metric space, for the curvatures of the 2-dimensional
constant-curvature model planes (or `ℝ`-tree at curvature `-∞`) into which the
space embeds isometrically.

The previous edition `mo-450236-c2` formalized only the universal existence of
two distinct admissible curvatures via arbitrary choice functions, which is
refuted by a degenerate tripod metric without characterizing the set of
admissible curvatures or addressing the existence of an explicit formula.

The coordinate model definitions `Distances`, `IsFourMetric`, `treeModel`,
`flatModel`, `sphereModel`, `hyperbolicModel`, and `embeds` are reused from
`mo-450236-c2`. This statement gives the complete answer in three parts:
1. An exact implicit characterization of all admissible curvatures for every
   4-element metric space purely in terms of its distance matrix (the four-point
   tree condition at `-∞`, the Cayley-Menger determinant at `0`, the triangle
   perimeter bound and spherical cosine Gram determinant at `s^2 > 0`, and the
   hyperbolic cosine Gram determinant at `-s^2 < 0`).
2. Non-existence of a radical closed-form formula even for `cos (√κ)`: there is
   an integer-distance 4-element metric space with strict triangle inequalities
   whose admissible curvatures are exactly `{-∞, κ}` (`κ > 0`), yet
   `cos (√κ)` (as an element of `ℂ`) is not solvable by radicals over `ℚ`.
3. Non-existence of any algebraic relation for `κ` in terms of the six
   distances: no nonzero 7-variable real polynomial vanishes at
   `(d 0 1, d 0 2, d 0 3, d 1 2, d 1 3, d 2 3, κ)` across all strict 4-element
   metric spaces and their negative embedding curvatures.
-/

namespace OMA.S_mo_450236_c3

abbrev Distances := Fin 4 → Fin 4 → ℝ

def IsFourMetric (d : Distances) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, i ≠ j → 0 < d i j) ∧
  (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k)

def treeModel (d : Distances) : Prop :=
  ∀ i j k l, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)

def flatModel (d : Distances) : Prop :=
  ∃ x y : Fin 4 → ℝ, ∀ i j,
    (x i - x j)^2 + (y i - y j)^2 = d i j ^ 2

def sphereModel (d : Distances) (s : ℝ) : Prop :=
  ∃ x y z : Fin 4 → ℝ, ∀ i j, s * d i j ≤ Real.pi ∧
    x i * x j + y i * y j + z i * z j = Real.cos (s * d i j)

def hyperbolicModel (d : Distances) (s : ℝ) : Prop :=
  ∃ t x y : Fin 4 → ℝ, (∀ i, 0 < t i) ∧ ∀ i j,
    t i * t j - x i * x j - y i * y j = Real.cosh (s * d i j)

def embeds (d : Distances) (K : WithBot ℝ) : Prop :=
  (K = ⊥ ∧ treeModel d) ∨ (K = ↑(0 : ℝ) ∧ flatModel d) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(s^2) ∧ sphereModel d s) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(-(s^2)) ∧ hyperbolicModel d s)

def cayleyMenger (d : Distances) : Matrix (Fin 5) (Fin 5) ℝ :=
  Fin.cases (Fin.cases 0 (fun _ => 1))
    (fun i => Fin.cases 1 (fun j => d i j ^ 2))

noncomputable def sphereGram (d : Distances) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Real.cos (s * d i j)

noncomputable def hyperbolicGram (d : Distances) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Real.cosh (s * d i j)

def implicitAdmissible (d : Distances) (K : WithBot ℝ) : Prop :=
  (K = ⊥ ∧ treeModel d) ∨
  (K = ↑(0 : ℝ) ∧ (cayleyMenger d).det = 0) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(s ^ 2) ∧
    (∀ i j k, s * (d i j + d j k + d k i) ≤ 2 * Real.pi) ∧
    (sphereGram d s).det = 0) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(-(s ^ 2)) ∧ (hyperbolicGram d s).det = 0)

theorem main :
    (∀ d : Distances, IsFourMetric d → ∀ K : WithBot ℝ,
      embeds d K ↔ implicitAdmissible d K) ∧
    (∃ d : Distances, IsFourMetric d ∧
      (∀ i j, ∃ n : ℕ, d i j = n) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i k < d i j + d j k) ∧
      ∃ κ : ℝ, 0 < κ ∧
        (∀ K : WithBot ℝ, embeds d K ↔ K = ⊥ ∨ K = ↑κ) ∧
        ((Real.cos (Real.sqrt κ) : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ) ∧
    (∀ P : MvPolynomial (Fin 7) ℝ,
      (∀ d : Distances, IsFourMetric d →
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i k < d i j + d j k) →
        ∀ κ : ℝ, κ < 0 → embeds d (↑κ) →
          MvPolynomial.eval ![d 0 1, d 0 2, d 0 3, d 1 2, d 1 3, d 2 3, κ] P = 0) →
      P = 0) := by
  sorry

end OMA.S_mo_450236_c3
