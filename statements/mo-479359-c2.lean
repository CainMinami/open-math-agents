-- corrects: mo-479359
import Mathlib

/-!
A question about the Leray-Serre spectral sequence of the Borel fibration, https://mathoverflow.net/questions/479359
Credit: @pankajarm
Partial answer for the circle, in algebraic form: `R = ℚ[X]` stands for `H^*(BG)`, a module or algebra `H` over `R` for `H_G^*(X)`, and `i` for the
restriction to the fibre, whose kernel is `X H` as in the Gysin sequence. (1) Injectivity of `π` and `i(a) ≠ 0` do not imply that `a` is
non-torsion: in `H = ℚ[X] × ℚ` with `π(p) = (p, p(0))` the class `a = (0, 1)` has `i(a) ≠ 0` and `X a = 0`. This is the algebra of a fixed point
together with a free orbit. (2) If no nonzero element of `H` is divisible by all powers of `X`, then all `a` with `i(a) ≠ 0` are
non-torsion exactly when `H` is torsion-free. No topological space or spectral sequence is formalized; tori of higher rank and the
questions about the map `ψ` and the filtration are not covered.
-/

namespace OMA.S_mo_479359_c2

open Polynomial

/-- `a` is not killed by any nonzero polynomial. -/
def NonTorsion {H : Type} [AddCommGroup H] [Module ℚ[X] H] (a : H) : Prop := ∀ r : ℚ[X], r ≠ 0 → r • a ≠ 0

/-- The map `p ↦ (p, p(0))`. -/
noncomputable def π : ℚ[X] →+* ℚ[X] × ℚ := (RingHom.id ℚ[X]).prod (evalRingHom 0)

/-- The restriction `(p, c) ↦ (p(0), c)`. -/
noncomputable def i : ℚ[X] × ℚ →+* ℚ × ℚ := (evalRingHom 0).prodMap (RingHom.id ℚ)

theorem main :
    (Function.Injective π ∧ (∀ h, i h = 0 ↔ ∃ h', h = π X * h') ∧
      (∀ h, (∀ n : ℕ, ∃ h', h = π X ^ n * h') → h = 0) ∧
      i (0, 1) ≠ 0 ∧ π X * (0, 1) = 0) ∧
    (∀ (H V : Type) [AddCommGroup H] [Module ℚ[X] H] [AddCommGroup V] (j : H →+ V),
      (∀ h : H, j h = 0 ↔ ∃ h' : H, h = (X : ℚ[X]) • h') →
      (∀ h : H, (∀ n : ℕ, ∃ h' : H, h = (X : ℚ[X]) ^ n • h') → h = 0) →
      ((∀ a : H, j a ≠ 0 → NonTorsion a) ↔ ∀ h : H, h ≠ 0 → NonTorsion h)) := by sorry

end OMA.S_mo_479359_c2
