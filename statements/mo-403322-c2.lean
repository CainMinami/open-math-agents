-- corrects: mo-403322
import Mathlib

/-!
MathOverflow 403322. A sufficient condition for non-maximality in genus two.

The coefficient test says that f(X) divides some power of f(-X), i.e. reflection
preserves the geometric branch set. It works over every field of order 3 mod 4.
For a squarefree quintic there is one point at infinity. We use the power-sum
definition of the reciprocal zeros of the curve zeta function over all finite
extensions, with the usual pairing of product q. Indeed the point-count identity
is the logarithmic series identity for Z(T) = ∏ (1 - r T) / ((1-T)(1-qT)).
The maximal signed permutation group on two pairs contains a swap of one pair
fixing the other pointwise. Here even fixing one root forces all four fixed.
-/
namespace OMA.S_mo_403322_c2
open Polynomial

noncomputable def points {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (f : K[X]) : ℤ :=
  1 + ∑ x : K, (({y : K | y ^ 2 = f.eval x}.toFinset.card : ℕ) : ℤ)

def ZetaRoots {K : Type} [Field K] [Fintype K] (f : K[X])
    (a b c d : AlgebraicClosure ℚ) : Prop :=
  a * b = Fintype.card K ∧ c * d = Fintype.card K ∧
  ∀ (L : Type) [Field L] [Fintype L] [DecidableEq L] [Algebra K L],
    let n := Module.finrank K L
    a ^ n + b ^ n + c ^ n + d ^ n =
      (Fintype.card L : AlgebraicClosure ℚ) + 1 - points (f.map (algebraMap K L))

theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    ringChar K ≠ 2 → Fintype.card K % 4 = 3 →
    ∀ f : K[X], f.Monic → Squarefree f → f.natDegree = 5 →
    (∃ n : ℕ, f ∣ (f.comp (-X)) ^ n) →
    points f = (Fintype.card K : ℤ) + 1 ∧
    ∀ a b c d : AlgebraicClosure ℚ, ZetaRoots f a b c d →
      ((c = -a ∧ d = -b) ∨ (c = -b ∧ d = -a)) ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        σ a = a → σ b = b ∧ σ c = c ∧ σ d = d := by sorry

end OMA.S_mo_403322_c2
