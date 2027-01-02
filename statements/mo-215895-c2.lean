-- corrects: mo-215895
import Mathlib

/-!
Forbidding two disjoint triples gives the intersecting hypergraphs.
The input is an edge list with word-sized vertex identifiers. We count
edge inspections in full scans (filter, then head or emptiness).
Each inspection uses at most a constant number of word comparisons since
the paths and even the final candidate lists have bounded length.
The remaining list processing is bounded independently of input length.
-/
namespace OMA.S_mo_215895_c2

structure Edge where
  a : ℕ
  b : ℕ
  c : ℕ

def verts (e : Edge) := [e.a, e.b, e.c]

def Uniform (g : List Edge) := ∀ e ∈ g, (verts e).Nodup

def Intersecting (g : List Edge) :=
  ∀ e ∈ g, ∀ f ∈ g, ∃ x ∈ verts e, x ∈ verts f

def Proper (g : List Edge) (color : ℕ → Bool) :=
  ∀ e ∈ g, (∃ x ∈ verts e, color x = true) ∧ (∃ y ∈ verts e, color y = false)

def misses (s : List ℕ) (e : Edge) := (verts e).all fun x => !s.contains x

def explore (g : List Edge) (s : List ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([], 0)
  | n+1 =>
    match (g.filter (misses s)).head? with
    | none => ([], g.length)
    | some e =>
      let u := explore g (e.a :: s) n
      let v := explore g (e.b :: s) n
      let w := explore g (e.c :: s) n
      (verts e ++ u.1 ++ v.1 ++ w.1, g.length + u.2 + v.2 + w.2)

def bad (s : List ℕ) (e : Edge) :=
  misses s e || (verts e).all (fun x => s.contains x)

def solve (g : List Edge) : Option (List ℕ) × ℕ :=
  let t := explore g [] 3
  let candidates := t.1.sublists
  ((candidates.filter fun s => (g.filter (bad s)).isEmpty).head?,
    t.2 + candidates.length * g.length)

theorem main : ∀ g : List Edge, Uniform g → Intersecting g →
    (explore g [] 3).1.length ≤ 39 ∧
    (solve g).2 ≤ (13 + 2^39) * g.length ∧
    (∀ s, (solve g).1 = some s → Proper g (fun x => s.contains x)) ∧
    ((solve g).1 = none ↔ ¬ ∃ color, Proper g color) := by sorry

end OMA.S_mo_215895_c2
