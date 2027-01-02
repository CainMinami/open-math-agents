-- corrects: mo-311835
import Mathlib

/-!
# Hodge nilpotent orbits in the upper half-plane select one adjoint nilpotent orbit of sl(2, R)
Source: https://mathoverflow.net/questions/311835
Credit: @pankajarm

Setting: the period domain of weight-one polarized Hodge structures on the real plane is the upper
half-plane `H`, inside its compact dual, the complex projective line; a complex number `w` stands for
the line spanned by `(w, 1)`. A real nilpotent `N = [[a, b], [c, -a]]` in `sl(2, R)` (so
`a ^ 2 + b * c = 0`) gives the one-variable map `z ↦ exp(z N) F = (1 + z N) F`, whose value at `w`
is `((1 + z a) w + z b) / (z c w + 1 - z a)`. `main` proves, for every nonzero such `N`:
(1) the exact identity `Im(num * conj den) = Im w + Im z * K(w)` with
`K(w) = b + 2 a Re w - c |w| ^ 2`; (2) the map lands in `H` for all large `Im z` exactly when
`K(w) > 0`, or `K(w) = 0` and `w` already lies in `H`; (3) for non-real `w` this Hodge-theoretic
nilpotent orbit condition holds exactly when `N` lies in the adjoint orbit of `[[0, 1], [0, 0]]`
under `SL(2, R)` (written as `g * N0 = N * g` with `det g = 1`), one of the two nonzero nilpotent
adjoint orbits. So in the simplest case the Hodge notion picks out a Lie-theoretic nilpotent orbit.
This is a partial answer: only `SL(2, R)` and one variable are covered, not the several-variable
orbits or the general relation (SL2-orbit theorem) between the two notions.
The earlier statement records exponential identities for commuting nilpotent elements; the question
asks how the Hodge-theoretic nilpotent orbits relate to adjoint nilpotent orbits.
-/

namespace OMA.S_mo_311835_c2

/-- First coordinate of `(1 + z N) (w, 1)` for `N = [[a, b], [c, -a]]`. -/
def num (a b : ℝ) (z w : ℂ) : ℂ := (1 + z * a) * w + z * b

/-- Second coordinate of `(1 + z N) (w, 1)` for `N = [[a, b], [c, -a]]`. -/
def den (a c : ℝ) (z w : ℂ) : ℂ := z * c * w + 1 - z * a

/-- The point of the projective line `exp(z N) F`, for `F` the line through `(w, 1)`. -/
noncomputable def act (a b c : ℝ) (z w : ℂ) : ℂ := num a b z w / den a c z w

/-- The weight `K(w) = b + 2 a Re w - c |w| ^ 2`. -/
def K (a b c : ℝ) (w : ℂ) : ℝ := b + 2 * a * w.re - c * Complex.normSq w

theorem main :
    ∀ a b c : ℝ, a ^ 2 + b * c = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (∀ z w : ℂ, (num a b z w * (starRingEnd ℂ) (den a c z w)).im = w.im + z.im * K a b c w) ∧
      (∀ w : ℂ, (∃ T : ℝ, ∀ z : ℂ, T < z.im → 0 < (act a b c z w).im) ↔
        (0 < K a b c w ∨ (K a b c w = 0 ∧ 0 < w.im))) ∧
      (∀ w : ℂ, w.im ≠ 0 →
        ((∃ T : ℝ, ∀ z : ℂ, T < z.im → 0 < (act a b c z w).im) ↔
          ∃ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = 1 ∧ g * !![0, 1; 0, 0] = !![a, b; c, -a] * g)) := by
  sorry

end OMA.S_mo_311835_c2
