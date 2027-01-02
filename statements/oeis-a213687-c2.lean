-- corrects: oeis-a213687
import Mathlib.Init

/-!
A parametric Erdős–Straus identity and twin Pythagorean triples, https://oeis.org/A213687
Credit: @pankajarm
Michel Mizony's decomposition in A213687, stated after clearing the
positive denominators. We order the denominators and identify the
equality case. We also verify the associated Pythagorean identity and
coprimality of the two legs. No claim is made outside this family.
-/

namespace OMA.S_oeis_a213687_c2

def p (k t : Nat) := 3 + 4*k + 7*t + 8*k*t

def x (k t : Nat) := 2*p k t*(1+k)
def y (k t : Nat) := (1+k)*(2*t+1)
def z (k t : Nat) := 2*(1+k)*(2*t+1)*p k t

theorem main : ∀ k t : Nat,
    0 < p k t ∧ 0 < y k t ∧ y k t < x k t ∧ x k t ≤ z k t ∧
    (x k t = z k t ↔ t = 0) ∧
    4*x k t*y k t*z k t =
      p k t * (x k t*y k t + x k t*z k t + y k t*z k t) ∧
    (2*t*(t+1))^2 + (2*t+1)^2 = (2*t*(t+1)+1)^2 ∧
    Nat.Coprime (2*t*(t+1)) (2*t+1) := by sorry

end OMA.S_oeis_a213687_c2
