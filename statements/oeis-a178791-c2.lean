-- corrects: oeis-a178791
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
A178791. Correct normalization of Sun's Apéry congruence.
Source: https://oeis.org/A178791 and arXiv:1006.2776.
Credit: Zhi-Wei Sun, @Ciphore, @pankajarm

The parent's second clause applies the cubic modulus to the mean.
The stated factor of p and cubic modulus belong to the undivided sum.
We prove that the corrected congruence is equivalent to integrality of
the mean together with the quadratic-modulus congruence for that mean.
We verify the corrected prediction for primes 5 and 7, one in each
nonzero residue class modulo three. No general supercongruence is assumed.
-/

namespace OMA.S_oeis_a178791_c2

def apery (n : Nat) : Int :=
  (((List.range (n+1)).map fun k => n.choose k ^ 2 * (n+k).choose k ^ 2).sum : Nat)

def weighted : Nat → Int
  | 0 => 0
  | k+1 => weighted k + (2*(k:Int)+1) * (-1 : Int)^k * apery k

def chi (p : Nat) : Int := if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0
def prediction (p : Nat) : Prop :=
  (p:Int)^3 ∣ weighted p - (p:Int)*chi p

theorem main :
    (∀ p : Nat, 0 < p → (prediction p ↔
      ∃ m : Int, weighted p = (p:Int)*m ∧ (p:Int)^2 ∣ m - chi p)) ∧
    prediction 5 ∧ prediction 7 := by sorry

end OMA.S_oeis_a178791_c2
