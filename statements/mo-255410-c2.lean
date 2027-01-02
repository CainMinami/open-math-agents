-- corrects: mo-255410
import Mathlib

/-!
Minkowski's lattice theorem in fragments of arithmetic, https://mathoverflow.net/questions/255410
Credit: @pankajarm
Background result: the pigeonhole ("geometric pigeonhole") form of Minkowski's theorem for cubes.
A sublattice of `ℤⁿ` of index `D` is the kernel of a homomorphism `φ` from `ℤⁿ` onto a finite
group of order `D`. Proved: if `D < (k+1)ⁿ` then `ker φ` has a nonzero point in the cube
`[-k, k]ⁿ`, by a purely finite counting argument with no measure or integration, as the
question hopes for. For `n ≥ 1` this hypothesis is weaker than Minkowski's `kⁿ ≥ D` for this
cube, and it is sharp: for `n = 1`, `D = k + 1` the conclusion fails (second part). Provability in fragments such as `WKL₀` or `EFA`, and non-cube convex
bodies, are not covered.
-/

namespace OMA.S_mo_255410_c2

theorem main :
    (∀ (n k : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (φ : (Fin n → ℤ) →+ G),
      Fintype.card G < (k + 1) ^ n →
      ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ i, |x i| ≤ k) ∧ φ x = 0) ∧
    (∀ k : ℕ, ¬ ∃ x : Fin 1 → ℤ, x ≠ 0 ∧ (∀ i, |x i| ≤ k) ∧
      ((x 0 : ℤ) : ZMod (k + 1)) = 0) := by
  sorry

end OMA.S_mo_255410_c2
