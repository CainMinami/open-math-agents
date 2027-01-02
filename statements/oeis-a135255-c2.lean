-- corrects: oeis-a135255
import Mathlib.Init

/-!
Last-two-digit restrictions on Lyndon partial sums, https://oeis.org/A135255
Credit: @pankajarm
Partial answer for Jonathan Vos Post's digit conjecture. The parent conjoined
it with a separate Lyndon question, allowing a disproof via the latter alone.
After 1, 2 and m further binary Lyndon words, a sum with only digits 1 and 2
requires 5 to divide m+1 and a specific congruence on the count ending in 22.
We use the proper-suffix criterion and leave existence open.
-/

namespace OMA.S_oeis_a135255_c2

def digits (w : List Nat) : Prop := w ≠ [] ∧ ∀ d ∈ w, d = 1 ∨ d = 2

def lyndon (w : List Nat) : Prop :=
  digits w ∧ ∀ u v : List Nat, u ≠ [] → v ≠ [] → w = u ++ v → List.Lex (· < ·) w v

def decimal (w : List Nat) := w.foldl (fun a d => 10*a+d) 0

def total : List (List Nat) → Nat
  | [] => 1
  | w::ws => decimal w + total ws

def count22 : List (List Nat) → Nat
  | [] => 0
  | w::ws => (if decimal w % 100 = 22 then 1 else 0) + count22 ws

theorem main : ∀ ws : List (List Nat), (∀ w ∈ ws, lyndon w ∧ 2 ≤ w.length) →
    ∀ v, digits v → decimal v = total ([2]::ws) →
    5 ∣ (ws.length+1) ∧
    ((3 + 12*ws.length + 10*count22 ws)%100 = 11 ∨
     (3 + 12*ws.length + 10*count22 ws)%100 = 21) := by sorry

end OMA.S_oeis_a135255_c2
