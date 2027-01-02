-- corrects: mo-2897
import Mathlib

/-!
A group action of the Heisenberg group with special symmetries, https://mathoverflow.net/questions/2897
Credit: @pankajarm
For every d ≥ 1 and unit vector v ∈ ℂ^(ℤ/d) (coordinates `v : ZMod d → ℂ`), with the Weyl-Heisenberg operators
(X^a Z^b v)(k) = ω^(b(k-a)) v(k-a), ω = e^(2πi/d), the squared overlaps sum to d: Σ_{a,b} |⟨v, X^a Z^b v⟩|^2 = d.
Hence for d ≥ 2, if all d^2 - 1 non-central overlaps have the same modulus c, then c^2 = 1/(d+1), the constant
quoted in the question. This is a partial answer: existence of such v (Zauner's conjecture) is not covered.
-/

namespace OMA.S_mo_2897_c2

/-- The Weyl-Heisenberg operator `X^a Z^b` on `ℂ^(ℤ/d)`: `(X^a Z^b v)(k) = ω^(b(k-a)) v(k-a)`. -/
noncomputable def weyl (d : ℕ) [NeZero d] (a b : ZMod d) (v : ZMod d → ℂ) : ZMod d → ℂ :=
  fun k => ZMod.stdAddChar (b * (k - a)) * v (k - a)

/-- The overlap `⟨v, X^a Z^b v⟩ = Σ_k conj(v k) (X^a Z^b v)(k)`. -/
noncomputable def overlap (d : ℕ) [NeZero d] (a b : ZMod d) (v : ZMod d → ℂ) : ℂ :=
  ∑ k, star (v k) * weyl d a b v k

theorem main : ∀ (d : ℕ) [NeZero d] (v : ZMod d → ℂ), ∑ k, ‖v k‖ ^ 2 = 1 →
    (∑ a, ∑ b, ‖overlap d a b v‖ ^ 2 = (d : ℝ)) ∧
    (2 ≤ d → ∀ c : ℝ, (∀ a b : ZMod d, (a, b) ≠ (0, 0) → ‖overlap d a b v‖ = c) →
      c ^ 2 = 1 / ((d : ℝ) + 1)) := by sorry

end OMA.S_mo_2897_c2
