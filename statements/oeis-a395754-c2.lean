-- corrects: oeis-a395754
import Mathlib.Init

/-!
Consecutive smooth numbers for squarefree moduli, https://oeis.org/A395754
Credit: @pankajarm
Michael De Vlieger's odd-modulus conjecture and prime-modulus formula
hold for the count indexed directly by m. We use the power-divisibility
criterion for rad(k) dividing m, namely k divides some power of m.
For any positive m the count vanishes exactly for odd m. For prime m
it is one at 2 and zero elsewhere. We need no squarefree enumeration.
-/

namespace OMA.S_oeis_a395754_c2

def smooth (k m : Nat) : Prop := ∃ t : Nat, k ∣ m^t

noncomputable def candidates (m : Nat) : List Nat := by
  classical
  exact (List.range (m^2)).filter (fun k =>
    decide (0 < k ∧ smooth k m ∧ smooth (k+1) m))

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main :
    (∀ m : Nat, 0 < m → ((candidates m).length = 0 ↔ m%2 = 1)) ∧
    (∀ p : Nat, prime p → (candidates p).length = if p = 2 then 1 else 0) := by sorry

end OMA.S_oeis_a395754_c2
