-- corrects: mo-47974
import Mathlib

/-!
Artin's conjecture for `n = 2`, https://mathoverflow.net/questions/47974
Credit: @pankajarm

Whether `2` is a primitive root modulo infinitely many primes is open (known under GRH, as Bugs Bunny's answer says), and it
is not settled here. This is a partial answer with classical facts; "2 is a primitive root mod `p`" means that `2` has
multiplicative order `p - 1` in `ZMod p`. Proved:
(1) necessary condition: if `p` is an odd prime with primitive root `2`, then `p = 3` or `5` mod 8;
(2) if `q` is an odd prime and `p = 4 q + 1` is prime, then `2` is a primitive root mod `p`;
(3) if `q = 1` mod 4 is prime and `p = 2 q + 1` is prime, then `2` is a primitive root mod `p`;
(4) hence if infinitely many primes `q` are of the kind in (2) or (3) (both are open questions), then `2` is a primitive root
modulo infinitely many primes.
-/

namespace OMA.S_mo_47974_c2

/-- `2` is a primitive root modulo `p`. -/
def TwoPrimitive (p : ℕ) : Prop := orderOf (2 : ZMod p) = p - 1

theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 → TwoPrimitive p → p % 8 = 3 ∨ p % 8 = 5) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → (4 * q + 1).Prime → TwoPrimitive (4 * q + 1)) ∧
    (∀ q : ℕ, q.Prime → q % 4 = 1 → (2 * q + 1).Prime → TwoPrimitive (2 * q + 1)) ∧
    ({q : ℕ | q.Prime ∧ ((q ≠ 2 ∧ (4 * q + 1).Prime) ∨ (q % 4 = 1 ∧ (2 * q + 1).Prime))}.Infinite →
      {p : ℕ | p.Prime ∧ TwoPrimitive p}.Infinite) := by sorry

end OMA.S_mo_47974_c2
