-- corrects: mo-173033-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/173033/algorithms-for-computing-the-resilience-of-graphs

For the increasing property that there is no independent set of size k,
mo-173033-c2 bounds the number of candidate tuples. Here the recursive algorithm
returns both resilience values and its step count. The bound includes generating
and traversing the vertex list, visiting tuple prefixes, checking distinctness,
testing adjacency, and accumulating the scores. The two minima are independent.
The value `⊤` means that no edge deletion destroys the property.

The input is an adjacency matrix on `Fin n`, accessed through its decidable
adjacency predicate at unit cost. One step is a bounded number of word operations:
a scan charges one step for its base case and one per item for fixed work and
recursive call overhead, plus all steps of the item computation. List
construction from the vertex indices costs at most `n + 1` such steps.
The word model permits vertex indices, pointers, and the natural-number
counters used by the algorithm in a word. For fixed `k` their bit lengths
are O(log(n+2)).
-/

namespace OMA.S_mo_173033_c3
variable {α β : Type*} {n : ℕ}

def smallAlpha (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ xs : List (Fin n), xs.length = k → xs.Nodup →
    ∃ u ∈ xs, ∃ v ∈ xs, G.Adj u v

def scan (step : α → β → β × ℕ) : List α → β → β × ℕ
  | [], acc => (acc, 1)
  | x :: xs, acc =>
    let (acc', work) := step x acc
    let (out, rest) := scan step xs acc'
    (out, 1 + work + rest)

def occurrences (xs : List (Fin n)) (u : Fin n) : ℕ × ℕ :=
  scan (fun v count => (count + if v = u then 1 else 0, 0)) xs 0

def row (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vertices xs : List (Fin n)) (u : Fin n) : ℕ × ℕ :=
  scan (fun v count =>
    let (a, t) := occurrences xs u
    let (b, s) := occurrences xs v
    (count + if 0 < a ∧ 0 < b ∧ G.Adj u v then 1 else 0, t + s)) vertices 0

structure Totals where
  distinct : Bool
  sum : ℕ
  max : ℕ

abbrev Scores := WithTop ℕ × WithTop ℕ

def impossible : Scores := (⊤, ⊤)

def improve (a b : Scores) : Scores :=
  (min a.1 b.1, min a.2 b.2)

def summarize (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vertices xs : List (Fin n)) : Totals × ℕ :=
  scan (fun u acc =>
    let (a, t) := occurrences xs u
    let (d, s) := row G vertices xs u
    (⟨acc.distinct && decide (a ≤ 1), acc.sum + d, max acc.max d⟩, t + s))
    vertices ⟨true, 0, 0⟩

def score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vertices xs : List (Fin n)) : Scores × ℕ :=
  let (a, t) := summarize G vertices xs
  (if a.distinct then (↑(a.sum / 2), ↑a.max) else impossible, t + 1)

def explore (vertices : List (Fin n)) (evaluate : List (Fin n) → Scores × ℕ) :
    ℕ → List (Fin n) → Scores × ℕ
  | 0, xs => evaluate xs
  | k + 1, xs =>
    scan (fun u best =>
      let (next, work) := explore vertices evaluate k (u :: xs)
      (improve next best, work)) vertices impossible

def compute (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Scores × ℕ :=
  let vertices := List.finRange n
  let (answer, work) := explore vertices (score G vertices) k []
  (answer, n + 2 + work)

def leafBound (n k : ℕ) : ℕ :=
  n + 2 + n * (3 + k + n * (3 + 2 * k))

theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ H : SimpleGraph (Fin n), G ≤ H → smallAlpha k G → smallAlpha k H) ∧
      (compute k G).2 ≤ n + 2 + (n + 1) ^ k * leafBound n k ∧
      ∀ r : ℕ,
        ((compute k G).1.1 ≤ ↑r ↔ ∃ D : SimpleGraph (Fin n), D ≤ G ∧
          ¬ smallAlpha k (G \ D) ∧ Nat.card D.edgeSet ≤ r) ∧
        ((compute k G).1.2 ≤ ↑r ↔ ∃ D : SimpleGraph (Fin n), D ≤ G ∧
          ¬ smallAlpha k (G \ D) ∧ ∀ v : Fin n, Nat.card (D.neighborSet v) ≤ r) := by sorry

end OMA.S_mo_173033_c3
