-- corrects: mo-475391
import Mathlib

/-!
MathOverflow 475391, lexicographically largest incidence matrix.
Use row-major order. Keep an ordered partition of columns by the bits
already emitted. Score each remaining row by putting ones first within
each cell. Branch only on ties for the largest score.

The second component counts candidate row scores, one per remaining row
at each internal node (cache scores for tie selection). This is a search
work bound. Global time optimality is left open. With at most
b rows of any weight the branching factor is at most min b k at size k.
For distinct weights this gives m(m+1)/2 scores. Each partition has at
most n nonempty cells and a score takes linear work in n+1.
-/

namespace OMA.S_mo_475391_c2

abbrev Incidence (m n : ℕ) := Fin m → Fin n → Bool
abbrev Blocks (n : ℕ) := List (List (Fin n))
abbrev Word := List (List Bool)

variable {m n : ℕ}

def put (c : List (Fin n)) (B : Blocks n) : Blocks n :=
  if c.isEmpty then B else c :: B

def refineCols (f : Fin n → Bool) : Blocks n → Blocks n
  | [] => []
  | c :: B => put (c.filter f) (put (c.filter fun j => !f j) (refineCols f B))

def score (B : Blocks n) (f : Fin n → Bool) : List Bool :=
  (refineCols f B).flatten.map f

def best {α : Type} [LinearOrder α] (L : List (List α)) : List α :=
  L.max?.getD []

def rankRows (A : Incidence m n) (R : List (Fin m)) (B : Blocks n) :
    List Bool × List (Fin m) :=
  let table := R.map fun i => (i, score B (A i))
  let top := best (table.map Prod.snd)
  (top, (table.filter fun e => e.2 == top).map Prod.fst)

def search (A : Incidence m n) : ℕ → List (Fin m) → Blocks n → Word × ℕ
  | 0, _, _ => ([], 0)
  | k+1, R, B =>
    let ranked := rankRows A R B
    let children := ranked.2.map fun i =>
      search A k (R.erase i) (refineCols (A i) B)
    (ranked.1 :: best (children.map Prod.fst), R.length + (children.map Prod.snd).sum)

def budget (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k+1 + min b (k+1) * budget b k

def matrixWord (A : Incidence m n) (R : List (Fin m)) (C : List (Fin n)) : Word :=
  R.map fun i => C.map (A i)

def limited (A : Incidence m n) (R : List (Fin m)) (C : List (Fin n)) (b : ℕ) : Prop :=
  ∀ w : ℕ, (R.filter fun i => (C.map (A i)).count true == w).length ≤ b

theorem main : ∀ (m n : ℕ) (A : Incidence m n) (b : ℕ),
    limited A (List.finRange m) (List.finRange n) b →
    let result := search A m (List.finRange m) [List.finRange n]
    (∃ (R : List (Fin m)) (C : List (Fin n)), R.Perm (List.finRange m) ∧ C.Perm (List.finRange n) ∧
      result.1 = matrixWord A R C) ∧
    (∀ (R : List (Fin m)) (C : List (Fin n)), R.Perm (List.finRange m) → C.Perm (List.finRange n) →
      matrixWord A R C ≤ result.1) ∧
    result.2 ≤ budget b m ∧ (b = 1 → 2 * result.2 = m * (m+1)) := by sorry

end OMA.S_mo_475391_c2
