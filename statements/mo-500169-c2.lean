-- corrects: mo-500169
import Mathlib

/-!
# Functional equations of Deuring polynomial

Source: https://mathoverflow.net/questions/500169

For an odd prime p the Deuring polynomial is H_p(t) = sum over i from 0 to (p-1)/2 of
binom((p-1)/2, i)^2 t^i, and the question quotes the functional equation
H_p(t) = (-1)^((p-1)/2) H_p(1-t), an identity of polynomials over the field with p elements.
Here H_p is evaluated in ZMod p, and the identity is stated at every t in ZMod p; since
H_p has degree (p-1)/2 < p, this is equivalent to the polynomial identity over ZMod p.

What was corrected (issue #348038): the original edition stated the identity only for odd
primes p < 100, while the question states it for every odd prime p. This edition drops the
bound p < 100. The definition of H and the identity are unchanged.
-/

namespace OMA.S_mo_500169_c2

/-- The Deuring polynomial H_p evaluated at t in ZMod p. -/
def H (p : ℕ) (t : ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1), ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 * t ^ i

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ t : ZMod p, H p t = (-1) ^ ((p - 1) / 2) * H p (1 - t) := by
  sorry

end OMA.S_mo_500169_c2
