-- corrects: oeis-a383274
import Mathlib.Init

/-!
The lower summation limit in two conjectures, https://oeis.org/A383274
Credit: @pankajarm
Counterexamples to Zhi-Wei Sun's two printed congruences, both at p = 3.
We refute the p ≡ 3 (mod 20) cases with 0 < k < p. Negative terms are
moved to the left and the denominator five is cleared. Adding k = 0
repairs both congruences at this prime. No general repair is claimed.
The indexing issue also appears in the parent statement by @JeremyDevs.
-/

namespace OMA.S_oeis_a383274_c2

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, i+1 => binom n i + binom n (i+1)

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

def a (n : Nat) : Nat :=
  sum (fun i => sum (fun j =>
    (binom n i)^2 * (binom n j)^2 * binom (i+j) i * 2^(i+j)) (n+1)) (n+1)

def S (p : Nat) := sum (fun i => a (i+1)) (p-1)
def W (p : Nat) := sum (fun i => (8*(i+1)+5) * a (i+1)) (p-1)

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main :
    (¬∀ p, prime p → p % 20 = 3 → ∀ x y : Nat, 2*p = x^2 + 5*y^2 →
      (S p + 2*p) % (p^2) = (2*x^2) % (p^2)) ∧
    (¬∀ p, prime p → p % 20 = 3 → (5*W p) % (p^2) = (14*p) % (p^2)) ∧
    (a 0 + S 3 + 2*3) % 9 = (2*1^2) % 9 ∧
    (5*(5*a 0 + W 3)) % 9 = (14*3) % 9 := by sorry

end OMA.S_oeis_a383274_c2
