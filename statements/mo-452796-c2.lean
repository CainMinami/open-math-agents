-- corrects: mo-452796
import Mathlib

/-!
MathOverflow 452796. A layered dynamic program for cyclic adjacent gcds.
Each row stores a witness path. Only colours still possible on a future
edge need to occur in its key. For equal keys retain the largest count
of distinct colours already earned. Remaining lists preserve input order.
-/
namespace OMA.S_mo_452796_c2

def edges (a : ℤ) : List ℤ → Finset ℕ
  | [] => ∅
  | b :: bs => insert (Int.gcd a b) (edges b bs)

def score : List ℤ → ℕ
  | [] => 0
  | a :: xs => (edges a (xs ++ [a])).card

structure Row where
  start : ℤ
  path : List ℤ
  rest : List ℤ

def Row.tip (s : Row) := s.path.getLastD s.start
def Row.used (s : Row) := edges s.start s.path
def Row.key (s : Row) :=
  let vs := s.tip :: s.start :: s.rest
  (s.start, s.tip, s.rest, s.used.filter fun g =>
    ∃ x ∈ vs, ∃ y ∈ vs, Int.gcd x y = g)

def put (s : Row) : List Row → List Row
  | [] => [s]
  | t :: ts =>
    if s.key = t.key then
      if t.used.card ≤ s.used.card then s :: ts else t :: ts
    else t :: put s ts

def compact (xs : List Row) := xs.foldr put []

def Row.extend (s : Row) (x : ℤ) : Row :=
  ⟨s.start, s.path ++ [x], s.rest.erase x⟩

def advance (xs : List Row) :=
  compact (xs.flatMap fun s => s.rest.dedup.map s.extend)

def initial (p : List ℤ) :=
  compact (p.dedup.map fun x => (⟨x, [], p.erase x⟩ : Row))

def layers (p : List ℤ) : ℕ → List Row
  | 0 => initial p
  | n+1 => advance (layers p n)

def choose (p : List ℤ) : List Row → List ℤ
  | [] => p
  | s :: ss =>
    let q := choose p ss
    let w := s.start :: s.path
    if score q ≤ score w then w else q

def optimal (p : List ℤ) := choose p (layers p (p.length - 1))

theorem main : ∀ p : List ℤ, (optimal p).Perm p ∧
    ∀ q : List ℤ, q.Perm p → score q ≤ score (optimal p) := by sorry

end OMA.S_mo_452796_c2
