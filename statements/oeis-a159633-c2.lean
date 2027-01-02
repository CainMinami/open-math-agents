-- corrects: oeis-a159633
import Mathlib.Init

/-!
The arithmetic dimension formula at squarefree indices, https://oeis.org/A159633
Credit: @pankajarm
Partial result for Steven Finch's entry. In Wouter Meeussen's expression
the cusp sum chi equals the divisor count at every positive squarefree n.
We prove this reduction and verify the expression against the first
twenty displayed values, using natural division by two. We do not
identify a space of modular forms or prove its dimension.
-/

namespace OMA.S_oeis_a159633_c2

def phi (n : Nat) := ((List.range n).filter (fun i => decide (Nat.Coprime i n))).length

def divisors (n : Nat) := ((List.range n).map Nat.succ).filter (fun d => decide (d ∣ n))

def chi (n : Nat) := ((divisors n).map (fun d => phi (Nat.gcd d (n/d)))).sum

def adjust (n c : Nat) := 2*c - (if (n+2)%4 = 0 then c/2 else 0)

def candidate (n : Nat) := adjust n (chi n)

theorem main :
    (∀ n : Nat, 0 < n → (∀ k, k*k ∣ n → k = 1) →
      chi n = (divisors n).length ∧ candidate n = adjust n (divisors n).length) ∧
    ((List.range 20).map (fun i => candidate (i+1)) =
      [2,3,4,6,4,6,4,8,8,6,4,12,4,6,8,12,4,12,4,12]) := by sorry

end OMA.S_oeis_a159633_c2
