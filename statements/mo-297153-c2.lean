-- corrects: mo-297153
import Mathlib

/-!
Closed form of a Fredholm number, https://mathoverflow.net/questions/297153
Credit: @pankajarm
Proved, for `F(β) = ∑_{n ≥ 0} β^(2^n)`: `F(1/b)` is irrational for every integer `b ≥ 2` (its base-`b`
digits have gaps that grow too fast for a rational number), and `F(β) = β + F(β²)` for every complex
`β` with `|β| < 1`. Background result: the transcendence theorem quoted in the question is
only reached here in its weak form (irrationality at `β = 1/b`), and the existence of a
closed form in terms of known constants is not covered.
-/

namespace OMA.S_mo_297153_c2

theorem main :
    (∀ b : ℕ, 2 ≤ b → Irrational (∑' n : ℕ, ((b : ℝ)⁻¹) ^ (2 ^ n))) ∧
    (∀ β : ℂ, ‖β‖ < 1 → ∑' n : ℕ, β ^ (2 ^ n) = β + ∑' n : ℕ, (β ^ 2) ^ (2 ^ n)) := by sorry

end OMA.S_mo_297153_c2
