-- corrects: mo-253112
import Mathlib.Init

/-!
A sensitivity bound for the SK maximum, https://mathoverflow.net/questions/253112
Credit: @pankajarm
Background for the fluctuation question. With rational couplings indexed by
any finite list of ordered pairs, the squared difference of two maximum
energies is bounded by the list length times the sum of squared changes.
For the n by n array this gives the Lipschitz constant n in Frobenius norm.
The result is deterministic and does not assert Gaussian asymptotics.
-/

namespace OMA.S_mo_253112_c2

abbrev Edge := Nat × Nat
abbrev Spin := Nat → Bool

def total (f : Edge → Rat) : List Edge → Rat
  | [] => 0
  | x :: xs => f x + total f xs

def term (A : Edge → Rat) (s : Spin) (e : Edge) : Rat :=
  if s e.1 = s e.2 then A e else - A e

def peak (A : Edge → Rat) (L : List Edge) (m : Rat) : Prop :=
  (∃ s, total (term A s) L = m) ∧ ∀ s, total (term A s) L ≤ m

theorem main : ∀ (A B : Edge → Rat) (L : List Edge) (m n : Rat),
    peak A L m → peak B L n →
    (m-n)*(m-n) ≤ total (fun _ => 1) L *
      total (fun e => (A e-B e)*(A e-B e)) L := by sorry

end OMA.S_mo_253112_c2
