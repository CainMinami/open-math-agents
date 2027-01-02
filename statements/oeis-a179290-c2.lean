-- corrects: oeis-a179290
import Mathlib.Init

/-!
Thirty significant digits of the icosahedral edge length, https://oeis.org/A179290
Credit: @pankajarm
Using the entry's expression √(2 − 2/√5), encode a lower approximation
q/10^n by requiring the nonnegative difference 2 − (q/10^n)² to have
square at least 4/5. For each of the first thirty truncations we prove
that the listed decimal prefix is the greatest admissible numerator.
This uses integer comparisons and assumes the geometric formula.
-/

namespace OMA.S_oeis_a179290_c2

def digits : List Nat :=
  [1,0,5,1,4,6,2,2,2,4,2,3,8,2,6,7,2,1,2,0,5,1,3,3,8,1,6,9,6,9]

def prefixValue (n : Nat) := (digits.take (n+1)).foldl (fun a d => 10*a+d) 0

def lower (n q : Nat) : Prop :=
  let t := 10^(2*n)
  q^2 ≤ 2*t ∧ 4*t^2 ≤ 5*(2*t-q^2)^2

theorem main : ∀ i : Fin 30, ∀ q : Nat,
    lower i.val q ↔ q ≤ prefixValue i.val := by sorry

end OMA.S_oeis_a179290_c2
