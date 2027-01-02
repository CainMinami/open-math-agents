-- corrects: mo-126848
import Mathlib

/-!
Expected period of quadratic generator, https://mathoverflow.net/questions/126848
Credit: @pankajarm
Partial answer for an odd prime `p`. The eventual period of `X (n + 1) = a0 + a1 X n + a2 X n ^ 2` is modelled as the
minimal period of `X p`, which lies on the final cycle. Proved: if `a2 ≠ 0`, the generator has the same eventual period
as `y ↦ y ^ 2 + c` started at `a2 X 0 + a1 / 2`, with `c = a0 a2 + a1 / 2 - a1 ^ 2 / 4`; so the sum of the eventual periods
over all `(a0, a1, a2, X 0)` with `a2 ≠ 0` is `p (p - 1)` times the sum over all `(c, y)` for `y ↦ y ^ 2 + c`.
If `a2 = 0`, the eventual period is given exactly by the formula in `main`.
The asymptotic `√(π p / 2)` suggested by the numerics in the question is not proved.
-/

namespace OMA.S_mo_126848_c2

/-- The quadratic generator. -/
def quad {p : ℕ} (a0 a1 a2 : ZMod p) (x : ZMod p) : ZMod p := a0 + a1 * x + a2 * x ^ 2

/-- The eventual period: the minimal period of `X p`. -/
noncomputable def per {p : ℕ} (f : ZMod p → ZMod p) (x : ZMod p) : ℕ := Function.minimalPeriod f (f^[p] x)

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∀ a0 a1 a2 x : ZMod p, a2 ≠ 0 →
      per (quad a0 a1 a2) x = per (fun y => y ^ 2 + (a0 * a2 + a1 / 2 - a1 ^ 2 / 4)) (a2 * x + a1 / 2)) ∧
    (∑ a1 : ZMod p, ∑ a2 ∈ Finset.univ.filter (· ≠ (0 : ZMod p)), ∑ a0 : ZMod p, ∑ x : ZMod p, per (quad a0 a1 a2) x =
      p * (p - 1) * ∑ c : ZMod p, ∑ y : ZMod p, per (fun y => y ^ 2 + c) y) ∧
    (∀ a0 a1 x : ZMod p, per (quad a0 a1 0) x =
      if a1 = 0 then 1 else if a1 = 1 then (if a0 = 0 then 1 else p)
      else if x = a0 / (1 - a1) then 1 else orderOf a1) := by sorry

end OMA.S_mo_126848_c2
