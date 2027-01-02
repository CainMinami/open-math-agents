-- corrects: mo-484400
import Mathlib

/-!
About the Schauder Estimate in the paper of Yau regarding Calabi's conjecture,
https://mathoverflow.net/questions/484400
Credit: @pankajarm
The question is how the Hoelder seminorm of f = Laplacian(phi) can be dropped from the right side
when only the gradient of phi is to be bounded. `main` treats potentials on a flat torus that
depend on one real variable: u is C^2 and L-periodic, and the Laplacian is u''.
(1) For every exponent a in (0,1] there is a constant C depending only on L and a with
sup|u| + sup|u'| + [u']_a <= C (K + L^1 norm of u over a period) whenever |u''| <= K: the sup norm
of f suffices for the full C^{1,a} norm. (2) For the gradient alone even a one-sided bound
-m <= u'' is enough, with |u'| <= m L, and no L^1 norm is needed.
This is a partial answer: general compact Kaehler manifolds and functions of several variables
(where one would use L^p estimates or the Green function) are not covered.
-/

namespace OMA.S_mo_484400_c2

theorem main : ∀ L : ℝ, 0 < L →
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (u : ℝ → ℝ) (K : ℝ), ContDiff ℝ 2 u → Function.Periodic u L →
        (∀ x, |deriv (deriv u) x| ≤ K) →
        ∀ x y z w : ℝ, z ≠ w →
          |u x| + |deriv u y| + |deriv u z - deriv u w| / |z - w| ^ a ≤
            C * (K + ∫ t in (0 : ℝ)..L, |u t|)) ∧
    (∀ (u : ℝ → ℝ) (m : ℝ), ContDiff ℝ 2 u → Function.Periodic u L →
      (∀ x, -m ≤ deriv (deriv u) x) → ∀ x, |deriv u x| ≤ m * L) := by sorry

end OMA.S_mo_484400_c2
