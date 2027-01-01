-- corrects: mo-315352
import Mathlib

/-!
Generate every nonempty positional selection in nondecreasing sum order.
Equal values at different positions give separate choices.

The second component counts calls, including base cases, across all four
recursive routines. Each call does bounded local work in the unit-cost
arithmetic model with shared immutable list tails. In particular, shift
adds once per entry, combine compares cached totals, and emit tests only
the outer list constructor of each selection. The bound concerns total
generation time, excluding serialization of the shared output.
-/

namespace OMA.S_mo_315352_c2

abbrev Entry := ℤ × List ℤ

def earlier (x y : Entry) : Bool := decide (x.1 ≤ y.1)

def extend (a : ℤ) (e : Entry) : Entry := (a + e.1, a :: e.2)

def shift (a : ℤ) : List Entry → List Entry × ℕ
  | [] => ([], 1)
  | e :: es =>
    let r := shift a es
    (extend a e :: r.1, r.2 + 1)

def combine : List Entry → List Entry → List Entry × ℕ
  | [], ys => (ys, 1)
  | x :: xs, [] => (x :: xs, 1)
  | x :: xs, y :: ys =>
    if earlier x y then
      let r := combine xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := combine (x :: xs) ys
      (y :: r.1, r.2 + 1)

def build : List ℤ → List Entry × ℕ
  | [] => ([(0, [])], 1)
  | a :: xs =>
    let t := build xs
    let u := shift a t.1
    let v := combine t.1 u.1
    (v.1, t.2 + u.2 + v.2 + 1)

def emit : List Entry → List (List ℤ) × ℕ
  | [] => ([], 1)
  | e :: es =>
    let r := emit es
    (if e.2.isEmpty then r.1 else e.2 :: r.1, r.2 + 1)

def selections (xs : List ℤ) : List (List ℤ) × ℕ :=
  let t := build xs
  let r := emit t.1
  (r.1, t.2 + r.2)

theorem main : ∀ xs : List ℤ,
    (selections xs).1.Perm (xs.sublists.filter (· ≠ [])) ∧
    (selections xs).1.Pairwise (fun a b => a.sum ≤ b.sum) ∧
    (selections xs).1.length + 1 = 2 ^ xs.length ∧
    (selections xs).2 ≤ 7 * ((selections xs).1.length + 1) := by
  sorry

end OMA.S_mo_315352_c2
