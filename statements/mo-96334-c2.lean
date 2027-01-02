-- corrects: mo-96334
import Mathlib

/-!
MathOverflow 96334 asks how to compute OEIS A020473 far enough to reach e.g. n = 100.
Use units of 1/n!, so one copy of 1/d has integer weight n!/d.
The specification lists one total per multiplicity vector, retaining duplicates.
Each multiplicity runs from 0 to d since larger values alone exceed 1.

The algorithm processes large prime factors together. At a cut, the remaining
target must be divisible by the gcd of the processed weights and n!, and also
by the gcd of the remaining weights and n!. Store just the common multiples
in an array. This avoids allocating a table of length n! + 1.
-/

namespace OMA.S_mo_96334_c2

def denominators (n : ℕ) : List ℕ :=
  (List.range n |>.map Nat.succ).mergeSort fun a b =>
    decide (b.primeFactors.sup id ≤ a.primeFactors.sup id)

def totals (u : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => (List.range (d + 1)).flatMap fun b =>
      (totals u ds).map fun s => b * (u / d) + s

def egyptCount (n : ℕ) : ℕ :=
  (totals n.factorial (denominators n)).count n.factorial

def divisor (u : ℕ) : List ℕ → ℕ
  | [] => u
  | d :: ds => Nat.gcd (u / d) (divisor u ds)

structure Table where
  stride : ℕ
  entries : Array ℕ

def Table.read (a : Table) (t : ℕ) : ℕ :=
  if a.stride ∣ t then a.entries[t / a.stride]?.getD 0 else 0

def tabulate (u step : ℕ) (f : ℕ → ℕ) : Table :=
  let a := Array.ofFn fun i : Fin (u / step + 1) => f (i.val * step)
  ⟨step, a⟩

def dp (u : ℕ) : List ℕ → ℕ → Table
  | [], _ => ⟨1, #[1]⟩
  | d :: ds, p =>
    let w := u / d
    let next := dp u ds (Nat.gcd p w)
    tabulate u (Nat.lcm p (divisor u (d :: ds))) fun t =>
      ((List.range (d + 1)).map fun b =>
        if b * w ≤ t then next.read (t - b * w) else 0).sum

def fastCount (n : ℕ) : ℕ :=
  (dp n.factorial (denominators n) n.factorial).read n.factorial

theorem main : ∀ n : ℕ, fastCount n = egyptCount n := by sorry

end OMA.S_mo_96334_c2
