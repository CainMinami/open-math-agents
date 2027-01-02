-- corrects: mo-487472
import Mathlib

/-!
Is it possible to transform a univariate congruence equation into a multivariable system?,
https://mathoverflow.net/questions/487472
Credit: @pankajarm
The obstruction to the reduction, over the field ZMod p: each equation of the system factors as
(x_i - c_i)(x_0 + c_i) = d - c_i ^ 2, so for every x_0 avoiding the n values -c_i the auxiliary
variables are uniquely determined by an explicit formula, and the set of x_0 that extend to a solution
has at least p - n elements whatever d is. Hence solvability of the system says nothing about x_0 being
a square root of d. Coppersmith's method, integer lifts, small-root bounds and algebraic independence
over Z are not covered.
-/

namespace OMA.S_mo_487472_c2

/-- The system of the question, for the value `x0` of the distinguished variable. -/
def Sys {p : ℕ} (d : ZMod p) {n : ℕ} (c : Fin n → ZMod p) (x0 : ZMod p)
    (x : Fin n → ZMod p) : Prop :=
  ∀ i : Fin n, x i * x0 + c i * x i - c i * x0 - d = 0

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p),
      (∀ x0 : ZMod p, (∀ i, x0 + c i ≠ 0) →
          Sys d c x0 (fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
            ∀ x : Fin n → ZMod p, Sys d c x0 x →
              x = fun i => c i + (d - c i ^ 2) / (x0 + c i)) ∧
      (p - n : ℕ) ≤ {x0 : ZMod p | ∃ x, Sys d c x0 x}.ncard := by sorry

end OMA.S_mo_487472_c2
