-- corrects: mo-145776
import Mathlib

/-!
MathOverflow 145776. Locality means preservation of almost everywhere
agreement on measurable regions. The criterion tests linear channels on
pairs and on countably many disjoint pieces, without an extension operator.
The second test controls global square integrability even on unbounded regions.
-/
namespace OMA.S_mo_145776_c2
open MeasureTheory
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev H (n : ℕ) := Lp ℝ 2 (volume : Measure (X n))

def agree {n : ℕ} (s : Set (X n)) (u v : H n) : Prop :=
  ∀ᵐ x ∂volume, x ∈ s → u x = v x

def Local {n k : ℕ} (C : (Fin k → H n) → H n) : Prop :=
  ∀ u v s, MeasurableSet s → (∀ i, agree s (u i) (v i)) → agree s (C u) (C v)

/-- On disjoint regions take the prescribed value, and use zero outside. -/
noncomputable def paste {n : ℕ} (s : ℕ → Set (X n)) (g : ℕ → H n) (x : X n) : ℝ := by
  classical
  exact if h : ∃ j, x ∈ s j then g h.choose x else 0

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → ∀ A : H n → H n,
    (∃ (B : H n →ₗ[ℝ] (Fin k → H n)) (C : (Fin k → H n) → H n),
      Local C ∧ ∀ f, C (B f) = A f) ↔
    ∃ B : H n →ₗ[ℝ] (Fin k → H n),
      (∀ f g s, MeasurableSet s → (∀ i, agree s (B f i) (B g i)) → agree s (A f) (A g)) ∧
      (∀ (s : ℕ → Set (X n)) (f : ℕ → H n), (∀ j, MeasurableSet (s j)) →
        Pairwise (fun j l => Disjoint (s j) (s l)) →
        (∀ i, MemLp (paste s (fun j => B (f j) i)) 2 volume) →
        MemLp (paste s (fun j => A (f j))) 2 volume) := by sorry

end OMA.S_mo_145776_c2
