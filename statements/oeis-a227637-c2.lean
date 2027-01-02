-- corrects: oeis-a227637
import Mathlib

/-!
A227637 (https://oeis.org/A227637), Hardin and Barker.
Each candidate records the last three-bit row (most significant bit first)
and two flags saying which adjacent columns are already strictly ordered
by the prefix. Until the first difference, a decrease is forbidden.
Starting with a dummy all-zero row imposes no restriction on the first row.
After reading an output prefix we keep all compatible candidates together.
Branching once per next output digit therefore counts distinct arrays,
irrespective of how many input matrices realize each one.

The first identity multiplies the formal series by (1-x)^5 coefficientwise.
The numerator has degree six, so the homogeneous recurrence begins at seven.
-/

namespace OMA.S_oeis_a227637_c2

abbrev Candidates := List (ℕ × ℕ)

def bit (r i : ℕ) := r / 2^(2-i) % 2

def indicator (r s i : ℕ) : ℕ :=
  if bit r i * bit s (i+1) = bit r (i+1) * bit s i + 1 then 1 else 0

def advance (S : Candidates) (d : ℕ) : Candidates :=
  (S.flatMap fun (r,f) => ((List.range 8).drop r).filterMap fun s =>
    let x := bit s 0
    let y := bit s 1
    let z := bit s 2
    if indicator r s 0 + 2 * indicator r s 1 = d ∧
        (f % 2 = 1 ∨ x ≤ y) ∧ (f / 2 = 1 ∨ y ≤ z) then
      some (s, (if x < y then 1 else f % 2) + 2 * (if y < z then 1 else f / 2))
    else none).eraseDups

def count : ℕ → Candidates → ℤ
  | 0, S => if S.isEmpty then 0 else 1
  | n+1, S => count n (advance S 0) + count n (advance S 1) +
      count n (advance S 2) + count n (advance S 3)

def arrayCount : ℕ → ℤ
  | 0 => 0
  | n+1 => count (n+1) (advance [(0,0)] 0)

def numerator (n : ℕ) : ℤ :=
  match n with
  | 1 => 2
  | 2 => -5
  | 3 => 6
  | 4 => -2
  | 5 => -1
  | 6 => 1
  | _ => 0

def lag (d n : ℕ) : ℤ := if d ≤ n then arrayCount (n-d) else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n) ∧
    (∀ k : ℕ, arrayCount (k+7) = 5*arrayCount (k+6) - 10*arrayCount (k+5) + 10*arrayCount (k+4) - 5*arrayCount (k+3) + arrayCount (k+2)) := by sorry

end OMA.S_oeis_a227637_c2
