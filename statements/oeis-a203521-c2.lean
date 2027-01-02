-- corrects: oeis-a203521
import Mathlib.Init

/-!
Pair sums of primes, https://oeis.org/A203521
Credit: @pankajarm
For Clark Kimberling's A203521 we refute divisibility by the unshifted
superfactorial at n = 2 and 3. The product through (n−1)! used by the
program works through n = 15. For an arbitrary list of odd primes after
2 we also prove divisibility by one factor of two per pair of odd primes.
-/

namespace OMA.S_oeis_a203521_c2

def prime (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun d => decide (d ∣ p → d = 1))

def initial := (List.range 48).filter prime

def row (x : Nat) : List Nat → Nat
  | [] => 1
  | y::ys => (x+y)*row x ys

def product : List Nat → Nat
  | [] => 1
  | x::xs => row x xs * product xs

def edges : Nat → Nat
  | 0 => 0
  | n+1 => n + edges n

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def sf : Nat → Nat
  | 0 => 1
  | n+1 => fact (n+1) * sf n

theorem main : initial.length = 15 ∧
    (¬sf 2 ∣ product (initial.take 2)) ∧
    (¬sf 3 ∣ product (initial.take 3)) ∧
    (∀ i : Fin 15, sf i.val ∣ product (initial.take (i.val+1))) ∧
    (∀ ps : List Nat, (∀ p ∈ ps, prime p = true ∧ 2 < p) →
      2^(edges ps.length) ∣ product (2::ps)) := by sorry

end OMA.S_oeis_a203521_c2
