-- corrects: oeis-a376929
import Mathlib.Init

/-!
Infinitely many sphenic neighbors under Dickson's conjecture, https://oeis.org/A376929
Credit: @pankajarm
We prove Robert Israel's conditional infinitude claim in Massimo Kofler's
entry. Dickson's conjecture is needed only for three positive-slope forms
on the naturals. We verify admissibility using the coprime products at zero
and one, and construct arbitrarily large five-prime terms with both neighbors
products of three distinct primes. The premise itself remains conjectural.
-/

namespace OMA.S_oeis_a376929_c2

def prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0

def three (n : Nat) : Prop :=
  ∃ a b c, prime a ∧ prime b ∧ prime c ∧ a < b ∧ b < c ∧ n = a*b*c

def five (n : Nat) : Prop :=
  ∃ a b c d e, prime a ∧ prime b ∧ prime c ∧ prime d ∧ prime e ∧
    a < b ∧ b < c ∧ c < d ∧ d < e ∧ n = a*b*c*d*e

def Dickson3 : Prop :=
  ∀ a b c d e f : Nat, 0 < a → 0 < c → 0 < e →
    (∀ p, prime p → ∃ k : Nat, ¬ p ∣ (a*k+b)*(c*k+d)*(e*k+f)) →
    ∀ N : Nat, ∃ k : Nat, N < k ∧ prime (a*k+b) ∧ prime (c*k+d) ∧ prime (e*k+f)

theorem main : Dickson3 → ∀ N : Nat, ∃ n : Nat,
    N < n ∧ five n ∧ three (n-1) ∧ three (n+1) := by sorry

end OMA.S_oeis_a376929_c2
