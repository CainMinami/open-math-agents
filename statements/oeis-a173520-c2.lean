-- corrects: oeis-a173520
import Mathlib

namespace OMA.S_oeis_a173520_c2

/-!
OEIS A118371 and A173520, offset 1. Follow the A118371 Mathematica
algorithm, jumping directly to the least uncovered even number.
For the selected odd primes, bit i of odds records 2*i+1, and bit j
of covered records a representation of 2*j. Bits 0 and 1 are sentinels.
Incrementing covered flips its trailing ones and the first zero, so the
highest changed bit gives the next gap. The first prime complement in
ascending order is the largest possible new prime. Shifting the updated
odd mask by (p+1)/2 adds all pairs involving p, including p+p.
-/
/-- Subtraction flips the lowest set bit and all lower bits. -/
def leastOdd (mask : ℕ) := 2 * Nat.log2 (mask ^^^ (mask - 1)) + 1

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, mask =>
    if mask = 0 then [] else leastOdd mask :: unpack k (mask &&& (mask - 1))

/-- Trial division, terminating once the trial divisor exceeds the square root. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, d =>
    if n < d*d then true else if n % d = 0 then false else trial n fuel (d+1)

def isPrime (n : ℕ) : Bool := 2 ≤ n && trial n n 2

def grow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, odds, _ => odds
  | k+1, count, odds, covered =>
    let e := 2 * Nat.log2 (covered ^^^ (covered + 1))
    match (unpack count odds).find? (fun q => isPrime (e - q)) with
    | none => 0
    | some q =>
      let p := e - q
      let bits := odds ||| (1 <<< (p / 2))
      grow k (count + 1) bits (covered ||| (bits <<< (p / 2 + 1)))

/-- Start with 2 and 3 covering 4 and 6, then read out the set in order. -/
def goldbach (steps : ℕ) : List ℕ :=
  2 :: unpack (steps + 1) (grow steps 1 2 15)

/-- Stage through the insertion at 5518, reaching the published 5479 cutoff. -/
def source := goldbach 161

def partialSums (xs : List ℕ) : List ℕ :=
  (xs.scanl (· + ·) 0).drop 1

def primeSums (xs : List ℕ) : List ℕ :=
  (partialSums xs).filter isPrime

theorem main :
    source.length = 163 ∧ source.getLast? = some 5479 ∧
    (partialSums source).take 46 =
  [2, 5, 10, 17, 30, 49, 72, 103, 140, 183, 230, 283, 344, 423, 506, 607, 714, 823, 936,
   1067, 1206, 1363, 1530, 1729, 1940, 2191, 2460, 2741, 3024, 3317, 3624, 3937, 4274, 4657,
   5058, 5479, 5910, 6349, 6798, 7255, 7746, 8255, 8776, 9299, 9868, 10469] ∧
    primeSums (source.take 56) =
      [2, 5, 17, 103, 283, 607, 823, 2741, 4657, 5479, 13177, 16369] ∧
    (primeSums (source.take 36)).filter (fun n => source.contains n) =
      [2, 5, 283, 5479] := by sorry

end OMA.S_oeis_a173520_c2
