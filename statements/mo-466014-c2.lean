-- corrects: mo-466014
import Mathlib

/-!
# A defining function after Milnor rounding

MathOverflow 466014, zarathustra. The construction uses Pierre PC's suggestion
in the comments. We use the two given defining functions as collar parameters.

We state the result in charts of the atlas specified in the question. X and Y
are the underlying sets of the compactifications, with boundaries B and C.
The global formula is tested in *every* chart of the two following forms.
No compactness or collar existence theorem is needed once these charts are given.

* Off the double boundary, c parametrizes the product in ordinary coordinates.
  On the chart domain S, the two lifted defining functions have smooth ambient
  representatives a,b with nonzero differential at their respective zeros.
* In a pair of collars, c parametrizes the product BEFORE rounding, with
  arbitrary tangential coordinates y (including dimension zero). Smoothness
  is tested AFTER rounding by an ambient extension in (y,2ab,a²-b²).
  For the compactified line the second collar is taken at either end.

Only the coordinate identities of the parametrizations are used, so the tests
also apply without imposing injectivity or restricting to a particular atlas.
The last assertion treats the separate inverse-square proposal on the interior.
-/

namespace OMA.S_mo_466014_c2

open Set
open scoped ContDiff

abbrev Coord (n : ℕ) := Fin n → ℝ

noncomputable def rounded {n : ℕ} (y : Coord n) (a b : ℝ) : Coord n × ℝ × ℝ :=
  (y, 2 * (a * b), a ^ 2 - b ^ 2)

def Ordinary {X Y : Type} (r : X → ℝ) (s : Y → ℝ) (R : X × Y → ℝ) : Prop :=
  ∀ (n : ℕ) (S : Set (Coord n)) (z : Coord n) (c : Coord n → X × Y)
    (a b : Coord n → ℝ), z ∈ S →
    (∀ w ∈ S, r (c w).1 = a w ∧ s (c w).2 = b w) →
    ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ b z →
    (a z = 0 → fderiv ℝ a z ≠ 0) → (b z = 0 → fderiv ℝ b z ≠ 0) →
    (a z ≠ 0 ∨ b z ≠ 0) →
    ∃ g : Coord n → ℝ, (∀ w ∈ S, g w = R (c w)) ∧ ContDiffAt ℝ ∞ g z ∧
      (R (c z) = 0 → fderiv ℝ g z ≠ 0)

def Collars {X Y : Type} (r : X → ℝ) (s : Y → ℝ) (R : X × Y → ℝ) : Prop :=
  ∀ (n : ℕ) (V : Set (Coord n)) (u v : ℝ) (c : Coord n → ℝ → ℝ → X × Y),
    IsOpen V → 0 < u → 0 < v →
    (∀ y ∈ V, ∀ a ∈ Ico 0 u, ∀ b ∈ Ico 0 v,
      r (c y a b).1 = a ∧ s (c y a b).2 = b) →
    ∃ g : Coord n × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ p, fderiv ℝ g p ≠ 0) ∧
      ∀ y ∈ V, ∀ a ∈ Ico 0 u, ∀ b ∈ Ico 0 v, g (rounded y a b) = R (c y a b)

def InverseRadiusObstruction : Prop :=
  ∀ (n : ℕ) (y : Coord n) (u v : ℝ), 0 < u → 0 < v →
    ¬ ∃ (U : Set (Coord n × ℝ × ℝ)) (g : Coord n × ℝ × ℝ → ℝ),
      IsOpen U ∧ (y, 0, 0) ∈ U ∧ DifferentiableAt ℝ g (y, 0, 0) ∧
      g (y, 0, 0) = 0 ∧
      ∀ a ∈ Ioo 0 u, ∀ b ∈ Ioo 0 v, rounded y a b ∈ U →
        g (rounded y a b) = a * b / Real.sqrt (a ^ 2 + b ^ 2)

theorem main :
    (∀ (X Y : Type) (B : Set X) (C : Set Y) (r : X → ℝ) (s : Y → ℝ),
      (∀ x, r x = 0 ↔ x ∈ B) → (∀ x, x ∉ B → 0 < r x) →
      (∀ y, s y = 0 ↔ y ∈ C) → (∀ y, y ∉ C → 0 < s y) →
      ∃ R : X × Y → ℝ, (∀ p, R p = 2 * (r p.1 * s p.2)) ∧
        (∀ p, R p = 0 ↔ p.1 ∈ B ∨ p.2 ∈ C) ∧
        (∀ p, p.1 ∉ B → p.2 ∉ C → 0 < R p) ∧
        Ordinary r s R ∧ Collars r s R) ∧ InverseRadiusObstruction := by
  sorry

end OMA.S_mo_466014_c2
