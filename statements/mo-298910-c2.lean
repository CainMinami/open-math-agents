-- corrects: mo-298910
import Mathlib

/-!
Efficient algorithm to compute resultants of sparse polynomials?,
https://mathoverflow.net/questions/298910
Credit: @pankajarm
Correctness of the standard root-sharing test over 𝔽₂ that avoids the Sylvester matrix.
For f, g over ZMod 2 with g monic: (1) f and g share a root in the algebraic closure iff
f mod g and g are not coprime; (2) the residues X^(2^k) mod g, which reduce each sparse
monomial of f, are obtained by k successive squarings mod g; (3) 1 is a root of f iff f has an
even number of nonzero coefficients. This is a partial answer: running-time bounds, and the
question whether the test can be done in time polynomial in n, are not covered.
-/

namespace OMA.S_mo_298910_c2

open Polynomial

/-- `X ^ (2 ^ k)` reduced modulo `g`, computed by repeated squaring. -/
noncomputable def sqMod (g : (ZMod 2)[X]) : ℕ → (ZMod 2)[X]
  | 0 => X %ₘ g
  | k + 1 => (sqMod g k) ^ 2 %ₘ g

theorem main :
    (∀ f g : (ZMod 2)[X], g.Monic →
      ((∃ α : AlgebraicClosure (ZMod 2), aeval α f = 0 ∧ aeval α g = 0) ↔
        ¬ IsCoprime (f %ₘ g) g)) ∧
    (∀ (g : (ZMod 2)[X]) (k : ℕ), sqMod g k = X ^ (2 ^ k) %ₘ g) ∧
    (∀ f : (ZMod 2)[X], f.eval 1 = 0 ↔ Even f.support.card) := by
  sorry

end OMA.S_mo_298910_c2
