-- corrects: mo-429289
import Mathlib

/-!
Recover cyclotomic integer with bounded coefficients from its known associate, https://mathoverflow.net/questions/429289
Credit: @pankajarm
This is a partial answer. Cyclotomic integers are elements of `ℤ[x]/(Φ_n)`, with `ζ` the class of `x`. For every `n`,
`main` proves that `±ζ^k p` are associates of `p`. For `n = 4` it gives the full answer: every element is `a + bζ` with
unique integers `a, b`, and the associates of `a + bζ` are exactly the four elements with coefficient vectors `(a, b)`,
`(-a, -b)`, `(-b, a)`, `(b, -a)`, so the associates with bounded coefficients are found by testing these four vectors
(the unit group is `{±1, ±ζ}`, read off from the norm `a² + b²`). The values of `n` where the unit group is infinite, where
the real difficulty lies, are not covered.
-/

open Polynomial

namespace OMA.S_mo_429289_c2

/-- Cyclotomic integers `ℤ[x]/(Φ_n(x))`. -/
abbrev CycloInt (n : ℕ) := AdjoinRoot (cyclotomic n ℤ)

/-- The class `ζ` of `x`. -/
noncomputable abbrev ζ (n : ℕ) : CycloInt n := AdjoinRoot.root (cyclotomic n ℤ)

theorem main :
    (∀ (n : ℕ) (p : CycloInt n) (k : ℕ), Associated p (ζ n ^ k * p) ∧ Associated p (-(ζ n ^ k * p))) ∧
    (∀ x : CycloInt 4, ∃! ab : ℤ × ℤ, x = (ab.1 : CycloInt 4) + (ab.2 : CycloInt 4) * ζ 4) ∧
    (∀ a b c d : ℤ,
      Associated ((a : CycloInt 4) + (b : CycloInt 4) * ζ 4) ((c : CycloInt 4) + (d : CycloInt 4) * ζ 4) ↔
        (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = a) ∨ (c = b ∧ d = -a)) := by sorry

end OMA.S_mo_429289_c2
