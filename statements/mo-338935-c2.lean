-- corrects: mo-338935
import Mathlib

/-!
# Polynomials vanishing almost everywhere
https://mathoverflow.net/questions/338935

Negative answer to the final sufficiency question. For a nonzero constant Q
the literal factor deg Q would force f to avoid every nonzero value, so
the only possible f would be identically zero.
We disprove this literal version and also the natural version using
max 1 (deg Q), retaining the stated factor for positive degrees and
testing even the zero polynomial. The examples satisfy a stronger uniform
agreement bound without the factor p^(1/2+ε), yet defeat every proposed
degree constant at arbitrarily large primes for every sublinear exponent.
-/

namespace OMA.S_mo_338935_c2

def Hard {p : ℕ} [Fact p.Prime] (ε B : ℝ) (f : ZMod p → ZMod p) : Prop :=
  ∀ P : MvPolynomial (Fin 2) (ZMod p),
    (∃! x : ZMod p, MvPolynomial.eval ![x, f x] P ≠ 0) →
    B * (p : ℝ) ^ (1 / 2 + ε) < P.totalDegree

theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ C : ℝ, 0 < C → ∀ N : ℕ,
      ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧
        (∃ f : ZMod p → ZMod p,
          (∀ Q : Polynomial (ZMod p), Q ≠ 0 →
            (Finset.univ.filter fun x => f x = Q.eval x).card ≤ 3 * Q.natDegree) ∧
          Hard ε C f) ∧
        (∃ f : ZMod p → ZMod p,
          (∀ Q : Polynomial (ZMod p),
            (Finset.univ.filter fun x => f x = Q.eval x).card ≤ 3 * max 1 Q.natDegree) ∧
          Hard ε C f) := by sorry

end OMA.S_mo_338935_c2
