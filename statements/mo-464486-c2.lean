-- corrects: mo-464486
import Mathlib

/-!
# Hunting an invisible target
https://mathoverflow.net/questions/464486

A policy sees the chronological list of previous answers (true means correct).
Its own past guesses can be recovered from the policy and this list.
Fixing all private random bits also gives such a policy, so averaging over
independent private randomness cannot improve a uniform upper bound.

Each entry of a position list represents one compatible walk prefix. Keeping
duplicates preserves the relative probabilities. Each prefix has three equally
likely extensions. The score counts hits summed over all complete walks:
each current hit contributes once for each of the 3^n possible suffixes.
-/

namespace OMA.S_mo_464486_c2

abbrev Policy := List Bool → ℤ

def advance (xs : List ℤ) : List ℤ :=
  xs.flatMap fun x => [x - 1, x, x + 1]

def observe (ys : List ℤ) (g : ℤ) (b : Bool) : List ℤ :=
  ys.filter fun y => (y == g) == b

def total : ℕ → List ℤ → Policy → ℕ
  | 0, _, _ => 0
  | n + 1, xs, p =>
    let ys := advance xs
    let hits := observe ys (p []) true
    hits.length * 3 ^ n +
      total n hits (fun h => p (true :: h)) +
      total n (observe ys (p []) false) (fun h => p (false :: h))

def expected (n : ℕ) (p : Policy) : ℚ :=
  (total n [0] p : ℚ) / 3 ^ n

/-- An integer strictly above every entry, representing all sure misses. -/
def outside : List ℤ → ℤ
  | [] => 0
  | x :: xs => max (x + 1) (outside xs)

def bestGuess (f : ℤ → ℕ) (initial : ℤ) : List ℤ → ℤ
  | [] => initial
  | x :: xs =>
    let y := bestGuess f initial xs
    if f y ≤ f x then x else y

def branch (g : ℤ) (k : Bool → Policy) : Policy
  | [] => g
  | b :: h => k b h

/-- Backward induction. For each candidate guess, recursively plan for both
answers, then select the candidate with the largest total score. -/
def hunt : ℕ → List ℤ → Policy
  | 0, _ => fun _ => 0
  | n + 1, xs =>
    let ys := advance xs
    let plan := fun g => branch g (fun b => hunt n (observe ys g b))
    plan (bestGuess (fun g => total (n + 1) xs (plan g)) (outside ys) ys)

theorem main : ∀ N : ℕ, 2 ≤ N → ∀ p : Policy,
    expected N p ≤ expected N (hunt N [0]) := by sorry

end OMA.S_mo_464486_c2
