-- corrects: mo-162458
import Mathlib

/-!
For an arbitrary cube homeomorphism, the countable observations invariant
under two steps must distinguish almost every point from its successor.
Both phases of each observation must be Lebesgue measurable, since a
homeomorphism need not preserve the Lebesgue measure class.
Source https://mathoverflow.net/questions/162458
-/
namespace OMA.S_mo_162458_c2

open MeasureTheory Set

abbrev Cube (n : ℕ) := ↥(Icc (0 : Fin n → ℝ) 1)

noncomputable def leb (n : ℕ) : Measure (Cube n) :=
  Measure.comap (fun x : Cube n => x.val) volume

theorem main : ∀ (n : ℕ) (T : Cube n ≃ₜ Cube n),
    (∃ A B C : Set (Cube n),
      NullMeasurableSet A (leb n) ∧ NullMeasurableSet B (leb n) ∧
      NullMeasurableSet C (leb n) ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = univ ∧ T '' A = B ∧ T '' B = A ∧ leb n C = 0) ↔
    ∃ D : ℕ → Set (Cube n),
      (∀ i, NullMeasurableSet (D i) (leb n) ∧
        NullMeasurableSet (T ⁻¹' D i) (leb n) ∧
        ∀ x, T (T x) ∈ D i ↔ x ∈ D i) ∧
      leb n {x | ∀ i, x ∈ D i ↔ T x ∈ D i} = 0 := by sorry

end OMA.S_mo_162458_c2
