-- corrects: mo-98766
import Mathlib

/-!
An exact integral evaluation of the semiprime sum in MathOverflow 98766.
See J. D. Lichtman, Translated sums of primitive sets, equations (1) and (2).
-/
namespace OMA.S_mo_98766_c2

/-- The prime zeta function on the real axis, used only for s > 1. -/
noncomputable def primeZeta (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (p.val : ℝ) ^ (-s)

theorem main :
    HasSum (fun r : {r : Nat.Primes × Nat.Primes // r.1.val ≤ r.2.val} =>
      1 / (((r.val.1.val : ℝ) * r.val.2.val) *
        Real.log ((r.val.1.val : ℝ) * r.val.2.val)))
      (∫ s : ℝ in Set.Ioi 1, (primeZeta s ^ 2 + primeZeta (2 * s)) / 2) := by sorry

end OMA.S_mo_98766_c2
