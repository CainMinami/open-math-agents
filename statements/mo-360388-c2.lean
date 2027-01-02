-- corrects: mo-360388
import Mathlib

/-!
Half integral weight modular forms that reduce to a nonzero constant modulo a given prime, https://mathoverflow.net/questions/360388
Credit: @pankajarm
Partial answer: no eta quotient or theta quotient is an example for an odd prime p. Let phi(q) be the Euler product
prod (1 - q^n) or theta(q) = 1 + 2q + 2q^4 + ..., and let F in Z[[q]] be a finite product of phi(q^d)^(r_d), r_d integers.
If p divides every coefficient of F after the constant one, then p - 1 divides the sum of the r_d, so the weight, half of
that sum, is an integer. This is sharp: prod (1-q^n)^p / (1-q^(pn)) (from Jeremy Rouse's answer) has weight (p-1)/2, constant
term 1 and all other coefficients divisible by p. For p = 2 theta itself works, as the question says.
Everything is stated for formal power series: modularity is not formalized, the weight is defined as half the exponent sum, and the
factor q^(sum of d r_d / 24) of an eta quotient is left out. Forms that are not such quotients are left open here.
-/

namespace OMA.S_mo_360388_c2

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The Euler product prod_{n ≥ 1} (1 - q^n) as a formal power series (eta without q^(1/24)). -/
noncomputable def euler : ℤ⟦X⟧ := ∏' n : ℕ, (1 - X ^ (n + 1))

/-- theta = sum over all integers n of q^(n^2) = 1 + 2q + 2q^4 + ... -/
noncomputable def theta : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else if IsSquare n then 2 else 0

/-- F is the product over d in S of phi(q^d)^(r d); negative powers are moved to the other side. -/
def IsQuotient (phi : ℤ⟦X⟧) (S : Finset ℕ) (r : ℕ → ℤ) (F : ℤ⟦X⟧) : Prop :=
  F * ∏ d ∈ S, (phi.subst (X ^ d : ℤ⟦X⟧)) ^ (-r d).toNat =
    ∏ d ∈ S, (phi.subst (X ^ d : ℤ⟦X⟧)) ^ (r d).toNat

/-- The weight of such a quotient: half the sum of the exponents. -/
def weight (S : Finset ℕ) (r : ℕ → ℤ) : ℚ := ((∑ d ∈ S, r d : ℤ) : ℚ) / 2

/-- All coefficients after the constant one are divisible by p, and the constant one is not. -/
def ConstantMod (p : ℕ) (F : ℤ⟦X⟧) : Prop :=
  ¬ (p : ℤ) ∣ coeff 0 F ∧ ∀ n, 1 ≤ n → (p : ℤ) ∣ coeff n F

theorem main :
    (∀ p : ℕ, p.Prime → 2 < p → ∀ phi : ℤ⟦X⟧, phi = euler ∨ phi = theta →
      ∀ (S : Finset ℕ) (r : ℕ → ℤ) (F : ℤ⟦X⟧), (∀ d ∈ S, 0 < d) → IsQuotient phi S r F →
        ConstantMod p F →
        ((p : ℤ) - 1) ∣ ∑ d ∈ S, r d ∧ ∃ k : ℤ, weight S r = k) ∧
    (∀ p : ℕ, p.Prime → ∃ F : ℤ⟦X⟧,
      IsQuotient euler {1, p} (fun d => if d = 1 then (p : ℤ) else -1) F ∧ ConstantMod p F ∧
        coeff 0 F = 1 ∧ weight {1, p} (fun d => if d = 1 then (p : ℤ) else -1) = ((p : ℚ) - 1) / 2) ∧
    (IsQuotient theta {1} (fun _ => 1) theta ∧ ConstantMod 2 theta ∧
      weight {1} (fun _ => 1) = 1 / 2) := by sorry

end OMA.S_mo_360388_c2
