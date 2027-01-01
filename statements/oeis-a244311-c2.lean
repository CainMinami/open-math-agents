-- corrects: oeis-a244311
import Mathlib

/-!
OEIS A244311, following M. F. Hasler's July 2020 clarification.
https://oeis.org/A244311

Use zero-based positions from the left. Each row stores a permutation P and
the distance k to the next start (the entire width for the last row).
The standard construction expands P to P d P and preserves the old overlap
with the next block. Its successive windows are the rotations of P d,
with gaps 1 inside the block and k+1 at the end. No minimality is assumed.
The sequence excludes single digits. The cutoff N is arbitrary.
-/

namespace OMA.S_oeis_a244311_c2

def expand (d k : ℕ) : List ℕ → List ℕ → List (List ℕ × ℕ)
  | [], r => [(d :: r, k + 1)]
  | a :: l, r => ((a :: l) ++ d :: r, 1) :: expand d k l (r ++ [a])

def rows : ℕ → List (List ℕ × ℕ)
  | 0 => [([], 0)]
  | d + 1 => (rows d).flatMap fun t => expand d t.2 t.1 []

def emit (rs : List (List ℕ × ℕ)) : List ℕ :=
  rs.flatMap fun t => t.1.take t.2

def standard (d : ℕ) := emit (rows d)

def decimal (p : ℕ) := (Nat.digits 10 p).reverse

def selected (p : ℕ) : List ℕ :=
  (standard (decimal p).length).map fun i => (decimal p)[i]!

def transform (p : ℕ) : ℕ :=
  (selected p).foldl (fun acc x => 10 * acc + x) 0

def termsBelow (N : ℕ) : List ℕ :=
  (List.range N).filter fun p => decide (10 ≤ p ∧ p.Prime ∧ (transform p).Prime)

theorem main :
    (∀ d : ℕ, (standard d).length = ∑ i ∈ Finset.range d, (i+1).factorial) ∧
    (∀ d : ℕ, ∀ w : List ℕ, w.Perm (List.range d) → w <:+: standard d) ∧
    (∀ N p : ℕ, p ∈ termsBelow N ↔
      10 ≤ p ∧ p < N ∧ p.Prime ∧ ∃ digits : List ℕ,
        List.Forall₂ (fun i x => (decimal p)[i]? = some x)
          (standard (decimal p).length) digits ∧
        (Nat.ofDigits 10 digits.reverse).Prime) ∧
    termsBelow 1000 = [13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991] := by sorry

end OMA.S_oeis_a244311_c2
