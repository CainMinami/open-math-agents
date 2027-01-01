-- corrects: mo-83764
import Mathlib

/-!
MathOverflow 83764, Invariance of dynamical system under a transformation.

In local coordinates, test the transformed equation on every velocity v.
A lift expresses the pulled-back columns as smooth combinations of the
original columns. Given any such lift, the remaining freedom is a smooth
correction taking values in the null controls. Only the restriction to
null controls needs to be tested for bijectivity. No constant rank or
independence of the control vector fields is assumed.
-/
namespace OMA.S_mo_83764_c2
open scoped ContDiff
abbrev Rn (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (U V : Set (Rn n)), IsOpen U → IsOpen V →
    ∀ (ψ φ : Rn n → Rn n), Set.MapsTo ψ U V → Set.MapsTo φ V U →
    Set.LeftInvOn φ ψ U → Set.RightInvOn φ ψ V →
    ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ φ V →
    ∀ F : Rn n → Rn m →L[ℝ] Rn n,
    let G := fun y => (fderiv ℝ φ (ψ y)).comp (F (ψ y))
    let Lift := fun A : Rn n → Rn m →L[ℝ] Rn m =>
      ContDiffOn ℝ ∞ A U ∧ ∀ y ∈ U, ∀ u, F y (A y u) = G y u
    (∃ M : Rn n → Rn m →L[ℝ] Rn m, ContDiffOn ℝ ∞ M U ∧
      ∀ y ∈ U, Function.Bijective (M y) ∧
        ∀ u v, F (ψ y) u = fderiv ℝ ψ y v ↔ v = F y (M y u)) ↔
    (∀ y ∈ U, LinearMap.range (G y).toLinearMap = LinearMap.range (F y).toLinearMap) ∧
    (∃ A, Lift A) ∧
    ∀ A, Lift A → ∃ K : Rn n → Rn m →L[ℝ] Rn m, ContDiffOn ℝ ∞ K U ∧
      ∀ y ∈ U, (∀ u, F y (K y u) = 0) ∧
        Set.BijOn (A y + K y) {u | F (ψ y) u = 0} {u | F y u = 0} := by sorry
end OMA.S_mo_83764_c2
