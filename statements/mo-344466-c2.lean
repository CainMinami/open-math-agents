-- corrects: mo-344466
import Mathlib

/-!
# Polynomial spectrum of the Hermite test equation in the Bargmann space

Source: https://mathoverflow.net/questions/344466
Credit: @yhay81

The parent statement asserted that the Hermite test equation `f''(z) + z * f'(z) + a * f(z) = 0`
has only the zero Bargmann-space solution for every `a in C`, which fails at `a = 0`
(constant function `1`) and in fact at every non-positive integer `a = -n`.

This corrected edition states the exact polynomial spectrum of the one-variable Hermite
differential operator `P |-> P'' + X * P' + C a * P` on `C[X]` (every polynomial lies in
the Bargmann space): there exists a nonzero polynomial `P : C[X]` satisfying
`P.derivative.derivative + X * P.derivative + C a * P = 0` if and only if `a = -n` for some
natural number `n`.

Not covered: non-polynomial entire Bargmann solutions and multivariable holonomic D-modules.
-/

namespace OMA.S_mo_344466_c2

open Polynomial

theorem main :
    ∀ a : ℂ,
      (∃ P : ℂ[X], P ≠ 0 ∧ P.derivative.derivative + X * P.derivative + C a * P = 0) ↔
        ∃ n : ℕ, a = -(n : ℂ) := by
  sorry

end OMA.S_mo_344466_c2
