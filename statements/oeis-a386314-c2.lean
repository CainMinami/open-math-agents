-- corrects: oeis-a386314
import Mathlib.Init

/-!
Unbounded reduced Collatz preimages, https://oeis.org/A386314
Credit: @pankajarm
Partial answer to Jules Beauchamp's comment on A386314. Every odd t
coprime to three has arbitrarily large odd preimages p coprime to three,
where a reduced step means 3p + 1 = 2^e t with e positive. For odd multiples of
three the set is bounded. No permutation claim is made.
-/

namespace OMA.S_oeis_a386314_c2

def good (t : Nat) := t % 2 = 1 ∧ t % 3 ≠ 0

def pre (p t : Nat) := good p ∧ ∃ e : Nat, 0 < e ∧ 3*p + 1 = 2^e*t

theorem main : ∀ t : Nat, t % 2 = 1 →
    (t % 3 ≠ 0 ↔ ∀ n : Nat, ∃ p, n < p ∧ pre p t) := by sorry

end OMA.S_oeis_a386314_c2
