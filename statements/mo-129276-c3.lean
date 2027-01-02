-- corrects: mo-129276-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/129276/on-dyadic-cubes

The previous edition gives surface-order bounds for coordinatewise solid compact sets.
For every bounded set, we bound the gap by the counts of open and closed cubes
meeting the frontier, respectively. The normalized gap is bounded below by the
volume of the frontier and above by the volume of its closed neighborhood of
one cube width in the supremum metric. In particular it converges to frontier
volume, even for sets which are not Lebesgue measurable. For compact sets, the
number of occupied columns gives another lower bound. The compact-fiber
maximum argument comes from mo-129276-c2. A projection with nonempty interior
and a frontier covered by finitely many Lipschitz images of bounded subsets
of codimension one together imply surface order. The closed unit disk satisfies
these conditions. The two-sided rate is in the sense of comparability by positive
constants.
-/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_129276_c3

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Index (d : ℕ) := Fin d → ℤ

noncomputable def side (n : ℤ) : ℝ := (2 : ℝ) ^ (-n)

noncomputable def lower {d : ℕ} (n : ℤ) (i : Index d) : Space d :=
  fun j => (i j : ℝ) * side n

noncomputable def upper {d : ℕ} (n : ℤ) (i : Index d) : Space d :=
  fun j => ((i j : ℝ) + 1) * side n

def openCube {d : ℕ} (n : ℤ) (i : Index d) : Set (Space d) :=
  Set.pi univ fun j => Ioo (lower n i j) (upper n i j)

def cube {d : ℕ} (n : ℤ) (i : Index d) : Set (Space d) :=
  Set.pi univ fun j => Ico (lower n i j) (upper n i j)

def closedCube {d : ℕ} (n : ℤ) (i : Index d) : Set (Space d) :=
  Set.pi univ fun j => Icc (lower n i j) (upper n i j)

def hits {d : ℕ} (E : Set (Space d)) (n : ℤ) : Set (Index d) :=
  {i | (cube n i ∩ E).Nonempty}

def inside {d : ℕ} (E : Set (Space d)) (n : ℤ) : Set (Index d) :=
  {i | cube n i ⊆ E}

noncomputable def gap {d : ℕ} (E : Set (Space d)) (n : ℤ) : ℕ :=
  (hits E n).ncard - (inside E n).ncard

noncomputable def normalized {d : ℕ} (E : Set (Space d)) (n : ℤ) : ℝ≥0∞ :=
  (gap E n : ℝ≥0∞) * (ENNReal.ofReal (side n)) ^ d

def project {d : ℕ} (x : Space (d + 1)) : Space d :=
  fun j => x j.succ

def coveredFrontier {d : ℕ} (E : Set (Space (d + 1))) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Set (Space d)) (F : Fin m → Space d → Space (d + 1))
    (K : Fin m → ℝ≥0),
    (∀ j, Bornology.IsBounded (S j) ∧ LipschitzOnWith (K j) (F j) (S j)) ∧
    frontier E ⊆ ⋃ j, F j '' S j

def surfaceOrder {d : ℕ} (E : Set (Space (d + 1))) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (2 : ℝ) ^ (n * d) ≤ (gap E n : ℝ) ∧
    (gap E n : ℝ) ≤ C * (2 : ℝ) ^ (n * d)

def unitDisk : Set (Space 2) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

theorem main :
    (∀ (d : ℕ) (E : Set (Space d)), Bornology.IsBounded E →
      (∀ n : ℤ,
        {i | (openCube n i ∩ frontier E).Nonempty}.ncard ≤ gap E n ∧
        gap E n ≤ {i | (closedCube n i ∩ frontier E).Nonempty}.ncard ∧
        volume (frontier E) ≤ normalized E n ∧
        normalized E n ≤ volume (Metric.cthickening (side n) (frontier E))) ∧
      Tendsto (fun n : ℕ => normalized E n) atTop (𝓝 (volume (frontier E)))) ∧
    (∀ (d : ℕ) (E : Set (Space (d + 1))), IsCompact E →
      (∀ n : ℤ, (hits (project '' E) n).ncard ≤ gap E n) ∧
      ((interior (project '' E)).Nonempty → coveredFrontier E → surfaceOrder E)) ∧
    surfaceOrder unitDisk := by sorry

end OMA.S_mo_129276_c3
