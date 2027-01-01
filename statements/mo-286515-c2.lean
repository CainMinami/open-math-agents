-- corrects: mo-286515
import Mathlib

/-!
# A common Perron family for the polynomials of MO 286515

The source asks for a number-theoretic identification. All the displayed
polynomials define Perron numbers. We require strict dominance over every
other complex root of the displayed polynomial, hence in particular over
all other algebraic conjugates. No Pisot bound is presumed.

Source https://mathoverflow.net/questions/286515
-/

namespace OMA.S_mo_286515_c2
open Polynomial

noncomputable def F (k : ℕ) : ℤ[X] := X ^ (k + 3) - 2 * X ^ (k + 2) + X - 1
noncomputable def G (k : ℕ) : ℤ[X] := X ^ (k + 4) - 2 * X ^ (k + 3) + X ^ (k + 2) - 1
noncomputable def C : ℤ[X] := X ^ 6 - 2 * X ^ 5 + X ^ 3 - X ^ 2 + X - 1
noncomputable def D : ℤ[X] := X ^ 5 - 2 * X ^ 4 + X ^ 2 - 1
noncomputable def E : ℤ[X] := X ^ 6 - 2 * X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - 1

def DefinesPerron (p : ℤ[X]) : Prop :=
  p.Monic ∧ ∃ b : ℝ, 1 < b ∧ b < 2 ∧ aeval (b : ℂ) p = 0 ∧
    ∀ z : ℂ, aeval z p = 0 → z ≠ (b : ℂ) → ‖z‖ < b

theorem main :
    (∀ k : ℕ, DefinesPerron (F k) ∧ DefinesPerron (G k)) ∧
    DefinesPerron C ∧ DefinesPerron D ∧ DefinesPerron E := by sorry

end OMA.S_mo_286515_c2
