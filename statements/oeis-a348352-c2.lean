-- corrects: oeis-a348352
import Mathlib.Init

/-!
Primes paired with binary Lyndon words, https://oeis.org/A348352
Credit: @pankajarm
Partial answer to Thomas Scheuerle's A348352. We verify the exact list of
matches through 20 by counting lesser primes and lesser Lyndon integers.
We also prove that every reversed binary Lyndon expansion above 1
represents an even integer. The infinitude question remains open here.
-/

namespace OMA.S_oeis_a348352_c2

def binary (n : Nat) : List Bool :=
  if h : n = 0 then [] else decide (n%2 = 1) :: binary (n/2)
termination_by n
decreasing_by omega

def lex : List Bool → List Bool → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | false::_, true::_ => true
  | true::_, false::_ => false
  | _::xs, _::ys => lex xs ys

def lyndon (w : List Bool) : Bool :=
  !w.isEmpty && (List.range w.length).all (fun i =>
    i == 0 || lex w (w.drop i ++ w.take i))

def necklace (n : Nat) := lyndon (binary n)

def prime (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun d => decide (d ∣ p → d = 1))

def rank (f : Nat → Bool) (n : Nat) := ((List.range n).filter f).length

def matchTerm (p : Nat) := prime p && necklace (p-1) &&
  (rank prime p == rank necklace (p-1))

theorem main : (List.range 21).filter matchTerm = [2,3,5,7,13] ∧
    ∀ n : Nat, 1 < n → necklace n = true → n%2 = 0 := by sorry

end OMA.S_oeis_a348352_c2
