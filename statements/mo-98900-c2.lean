-- corrects: mo-98900
import Mathlib

/-!
Deriving the Riemann non-trivial zeros from ζ_H(s,a) + ζ_H(s,1-a),
https://mathoverflow.net/questions/98900
Credit: @pankajarm
Background result: the identity in the asker's own answer, with the factor cos(πs/2) that the
answer omits: for real a (with a ∉ ℤ or s ≠ 1) and s ∉ {0, -1, -2, ...},
ζ(1-s,a) + ζ(1-s,1-a) = 4 (2π)^(-s) Γ(s) cos(πs/2) C(s,a), with C(s,a) = Σ cos(2πna) n^(-s)
(Mathlib's `cosZeta`). Also the answer's case a = 1/2: C(s,1/2) = (2^(1-s) - 1) ζ(s), proved
here only for Re s > 1. The other cases a = 1/3, 1/4, 1/6 and the claim that only these four
shifts work are not covered.
-/

namespace OMA.S_mo_98900_c2

open HurwitzZeta

theorem main :
    (∀ (a : ℝ) (s : ℂ), (∀ n : ℕ, s ≠ -n) → ((a : UnitAddCircle) ≠ 0 ∨ s ≠ 1) →
      hurwitzZeta a (1 - s) + hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (1 - s) =
        4 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (Real.pi * s / 2) *
          cosZeta a s) ∧
    (∀ s : ℂ, 1 < s.re →
      cosZeta ((1 / 2 : ℝ) : UnitAddCircle) s = (2 ^ (1 - s) - 1) * riemannZeta s) := by
  sorry

end OMA.S_mo_98900_c2
