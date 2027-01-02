-- corrects: mo-378574
import Mathlib.Init

/-!
Sign of the logarithmic derivative, https://mathoverflow.net/questions/378574
Credit: @pankajarm
Partial answer to Juu's bonus question, following KConrad's comment.
For rational formal power series, suppose F has order m and
F G = −z F′ + F z H with a regular correction H. Then the constant
coefficient of G is −m, and vanishes exactly at order zero.
This is the local coefficient argument only, without analytic continuation
or a proof of the prime number theorem.
-/

namespace OMA.S_mo_378574_c2

abbrev Series := Nat → Rat

def conv (f g : Series) : Nat → Rat
  | 0 => f 0 * g 0
  | n+1 => f (n+1) * g 0 + conv f (fun i => g (i+1)) n

def timesZ (h : Series) : Nat → Rat
  | 0 => 0
  | n+1 => h n

theorem main : ∀ (m : Nat) (F G H : Series),
    (∀ i, i < m → F i = 0) → F m ≠ 0 →
    (∀ n : Nat, conv F G n = -(n : Rat) * F n + conv F (timesZ H) n) →
    G 0 = -(m : Rat) ∧ (G 0 = 0 ↔ m = 0) := by sorry

end OMA.S_mo_378574_c2
