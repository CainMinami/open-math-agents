-- corrects: mo-350195
import Mathlib

/-!
For https://mathoverflow.net/questions/350195

A search with shrinking spotlights. Starting arbitrarily late, at round n we
may light up at most 8^n open balls of radius 4^(-n), with centers on the
target and no center inside another spotlight of that round. Can every
point be illuminated at least once? The same rules apply in every metric space.
-/
namespace OMA.S_mo_350195_c2

open Set
open scoped ENNReal NNReal

def searchable {X : Type} [MetricSpace X] (s : Set X) : Prop :=
  ∀ N : ℕ, ∃ F : ℕ → Finset X,
    (∀ n, (F n : Set X) ⊆ s ∧ (F n).card ≤ 8 ^ n ∧
      (F n : Set X).Pairwise fun x y => ((4 : ℝ≥0∞)⁻¹)^n ≤ edist x y) ∧
    ∀ x ∈ s, ∃ n ≥ N, ∃ y ∈ F n, edist x y < ((4 : ℝ≥0∞)⁻¹)^n

theorem main :
    ∃ c : ℝ≥0, 1 < c ∧ c < 2 ∧
      ∀ (X : Type) [MetricSpace X] (s : Set X),
        ((1 < dimH s ∧ dimH s < (c : ℝ≥0∞)) → searchable s) ∧
        (((c : ℝ≥0∞) < dimH s ∧ dimH s < 2) → ¬ searchable s) := by sorry

end OMA.S_mo_350195_c2
