-- corrects: mo-437442
import Mathlib

/-!
# Taylor subtraction for a divergent prime series

https://mathoverflow.net/questions/437442

With e = exp(1), take the finite part by removing the linear and quadratic
Taylor terms of -log(1-x) at zero from each prime contribution. HasSum
gives a common limit over arbitrary finite prime cutoffs, hence absolute
convergence over the reals. Subtracting only the linear term is insufficient.
The positive value depends on this prescription.
-/

namespace OMA.S_mo_437442_c2

noncomputable def x (p : Nat.Primes) : ℝ :=
  1 / Real.sqrt (Real.exp 1 * (p : ℝ))

noncomputable def term (p : Nat.Primes) : ℝ :=
  -Real.log (1 - x p) * Real.log (p : ℝ)

theorem main :
    (¬ Summable (fun p : Nat.Primes => term p - x p * Real.log (p : ℝ))) ∧
    ∃ R : ℝ, 0 < R ∧ HasSum (fun p : Nat.Primes =>
      term p - (x p + x p ^ 2 / 2) * Real.log (p : ℝ)) R := by
  sorry

end OMA.S_mo_437442_c2
