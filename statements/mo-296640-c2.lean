-- corrects: mo-296640
import Mathlib
open MeasureTheory

/-!
# Extending face-centroid data to a probability density

Source: https://mathoverflow.net/questions/296640
See reviews #184518 and #293710. In dimension zero the sole value is
fixed by normalization, independently of the prescribed mass on the
empty face. We consider all positive dimensions, keeping the original
normalization by intrinsic Hausdorff measure. Only nonempty faces have
centroids. The theorem concerns the continuous extension question.
-/

namespace OMA.S_mo_296640_c2
abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin n)

noncomputable def center (n : ℕ) (I : Finset (Fin n)) (hI : I.Nonempty) : Δ n := by
  classical
  letI : Nonempty (↥I) := Finset.Nonempty.to_subtype hI
  exact stdSimplex.map (S := ℝ) Subtype.val (stdSimplex.barycenter (X := ↥I))



def IsDistribution (n : ℕ) (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ I, 0 ≤ f I) ∧ (∑ I : Finset (Fin n), f I) = 1

noncomputable def simplexVolume (n : ℕ) : Measure (Δ n) :=
  Measure.hausdorffMeasure (((n - 1 : ℕ) : ℝ))

def HasExtension (n : ℕ) (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ g : Δ n → ℝ,
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂simplexVolume n) = 1 ∧
      ∀ (I : Finset (Fin n)) (hI : I.Nonempty), g (center n I hI) = f I

theorem main :
    ∀ (n : ℕ), 1 < n → ∀ f : Finset (Fin n) → ℝ,
      IsDistribution n f → HasExtension n f := by
  sorry


end OMA.S_mo_296640_c2
