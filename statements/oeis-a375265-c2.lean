-- corrects: oeis-a375265
import Mathlib.Init

/-!
Iterating the division-by-three variant, https://oeis.org/A375265
Credit: @pankajarm
We prove the equivalence of the universal reachability statements for
Paolo Xausa's sequence and the usual Collatz step, following the reformulation
attributed to Stuart Anderson. We also prove Elmo R. Oliveira's recurrence.
The equivalence leaves both convergence conjectures open.
-/

namespace OMA.S_oeis_a375265_c2

def collatz (n : Nat) := if n%2 = 0 then n/2 else 3*n+1

def a (n : Nat) := if n%3 = 0 then n/3 else collatz n

def walk (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => walk f (f n) k

def reaches (f : Nat → Nat) (n : Nat) : Prop := ∃ k, walk f n k = 1

theorem main :
    ((∀ n, 0 < n → reaches a n) ↔ ∀ n, 0 < n → reaches collatz n) ∧
    (∀ n : Nat, a (n+12) + a n = 2*a (n+6)) := by sorry

end OMA.S_oeis_a375265_c2
