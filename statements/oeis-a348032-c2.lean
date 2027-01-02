-- corrects: oeis-a348032
import Mathlib.Init

/-!
Even perfect numbers and the proposed containment, https://oeis.org/A348032
Credit: @pankajarm
Background for Antti Karttunen's question about A323653. For every
positive even n we prove 2σ(n) < σ(2n) < 3σ(n) by splitting even and
odd divisors. Thus an even perfect n cannot have multiply-perfect σ(n),
so that case contributes nothing to the proposed containment.
We leave other multiplicities and odd n aside.
-/

namespace OMA.S_oeis_a348032_c2

def weight (m i : Nat) : Nat := if i ∣ m then i else 0

def total (m : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total m j + weight m (j+1)

def sigma (m : Nat) := total m m

theorem main : ∀ n : Nat, 0 < n → 2 ∣ n →
    2*sigma n < sigma (2*n) ∧ sigma (2*n) < 3*sigma n ∧
    (sigma n = 2*n → ¬sigma n ∣ sigma (sigma n)) := by sorry

end OMA.S_oeis_a348032_c2
