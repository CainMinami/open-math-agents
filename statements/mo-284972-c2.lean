-- corrects: mo-284972
import Mathlib

/-!
About an algebraic construction of a sheaf of formal microdifferential operators,
https://mathoverflow.net/questions/284972
Credit: @pankajarm
Background result, in the commutative model case `A = ℂ[x]` with `S̃` the powers of the symbol `ξ` (so `S` is the
monic polynomials and `S⁻¹A` is `ℂ(x)`, modelled as `RatFunc ℂ`). It proves: every element is `a / s` with `s`
monic, `deg (a / s) = deg a - deg s`, and with `≤ n` in place of the printed `= n` the pieces `F n` form a
multiplicative, exhaustive, separated `ℤ`-filtration by additive subgroups. The completion, the noncommutative
case `D_X`, the comparison with Sato's sheaf and the literature question are not covered.
-/

namespace OMA.S_mo_284972_c2

open Polynomial

/-- The corrected filtration piece: zero, or degree at most `n`. -/
def F (n : ℤ) : Set (RatFunc ℂ) := {f | f = 0 ∨ f.intDegree ≤ n}

theorem main :
    (∀ f : RatFunc ℂ, ∃ a s : ℂ[X], s.Monic ∧
      f = algebraMap ℂ[X] (RatFunc ℂ) a / algebraMap ℂ[X] (RatFunc ℂ) s) ∧
    (∀ a s : ℂ[X], a ≠ 0 → s.Monic →
      (algebraMap ℂ[X] (RatFunc ℂ) a / algebraMap ℂ[X] (RatFunc ℂ) s).intDegree =
        (a.natDegree : ℤ) - s.natDegree) ∧
    Monotone F ∧
    (∀ n, (0 : RatFunc ℂ) ∈ F n ∧ (∀ f ∈ F n, ∀ g ∈ F n, f + g ∈ F n) ∧ ∀ f ∈ F n, -f ∈ F n) ∧
    (∀ m n, ∀ f ∈ F m, ∀ g ∈ F n, f * g ∈ F (m + n)) ∧
    (∀ f, ∃ n, f ∈ F n) ∧ (∀ f, (∀ n, f ∈ F n) → f = 0) := by sorry

end OMA.S_mo_284972_c2
