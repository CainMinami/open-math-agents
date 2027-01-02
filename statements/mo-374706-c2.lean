-- corrects: mo-374706
import Mathlib

/-!
Automorphism groups of the complex numbers, and other fields, https://mathoverflow.net/questions/374706
Credit: @pankajarm
Background result, by an argument that needs no choice (a remark: Lean itself assumes choice). A ring endomorphism `f` of `ℂ` is the identity or
complex conjugation if and only if it maps `ℝ` into `ℝ` (no continuity assumed; it uses that `ℝ` has only the
trivial endomorphism). So the wild automorphisms that choice provides are exactly those that do not map `ℝ` into `ℝ`.
The question (other fields with small automorphism groups in models of ZF) is not covered.
The parent only treated continuous endomorphisms.
-/

namespace OMA.S_mo_374706_c2

theorem main : ∀ f : ℂ →+* ℂ,
    (∀ x : ℝ, (f x).im = 0) ↔ (f = RingHom.id ℂ ∨ f = starRingEnd ℂ) := by sorry

end OMA.S_mo_374706_c2
