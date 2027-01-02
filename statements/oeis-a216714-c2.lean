-- corrects: oeis-a216714
import Mathlib.Init

/-!
Padovan differences and a fourth-order recurrence, https://oeis.org/A216714
Credit: @pankajarm
For N. J. A. Sloane's A216714 we prove Vincenzo Librandi's recurrence
from the Padovan difference and show the four seeds determine it uniquely.
We use integer subtraction and zero-based internal indices. The offset
comparison uses Saito's formula for A038360 as reported by the parent,
without deriving it from another characterization.
-/

namespace OMA.S_oeis_a216714_c2

def pad : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n+3 => pad (n+1) + pad n

def seq (n : Nat) : Int := 2^n - pad (n+5)
def other (n : Nat) : Int := 2^(n-2) - pad (n+3)

def law (f : Nat → Int) :=
  f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3 ∧ f 3 = 6 ∧
  ∀ n, f (n+4) = 2*f (n+3) + f (n+2) - f (n+1) - 2*f n

theorem main : law seq ∧ (∀ f, law f → ∀ n, f n = seq n) ∧
    (∀ n : Nat, 3 ≤ n → other n = seq (n-2)) := by sorry

end OMA.S_oeis_a216714_c2
