-- corrects: mo-209892
import Mathlib

/-!
# Weak connectivity with read-only outgoing adjacency lists

Source: https://mathoverflow.net/questions/209892
Adapted from @harryxo, open-math-agents mo-209892 (Apache-2.0).

Given the outgoing adjacency lists of a directed graph, can weak connectivity be tested
in time linear in the number of vertices and edges, with a linear number of working words?

The algorithm reads at most one vertex count worth of edges into each batch. Between
batches it retains a representative for each vertex. A star per old component, together
with the current batch, suffices to compute the next representatives by a graph traversal.

Formalization notes
* Vertices are numbered from zero. Input rows are read-only and may contain repeated
  entries and loops. Traversal ignores the direction of all entries.
* Time counts word operations up to fixed factors. The work count charges input scans,
  allocating and scanning vertex arrays, building both directions of each batch edge,
  and each step of the traversal. A traversal stack contains cursors into the temporary
  adjacency lists. Lists are linked and arrays are updated in place in the word model.
* Workspace counts words up to fixed factors, including those cursors, all temporary
  adjacency lists and arrays, and the current batch. There is no reverse index of the input.
* The empty graph is considered disconnected.
-/

namespace OMA.S_mo_209892_c2

abbrev Vertex (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := Vertex n × Vertex n
abbrev Rows (n : ℕ) := Vertex n → List (Vertex n)
abbrev Labels (n : ℕ) := Vector (Option (Vertex n)) n
abbrev Adjacency (n : ℕ) := Vector (List (Vertex n)) n

def Adj {n : ℕ} (rows : Rows n) (u v : Vertex n) : Prop :=
  v ∈ rows u ∨ u ∈ rows v

def WeaklyConnected {n : ℕ} (rows : Rows n) : Prop :=
  0 < n ∧ ∀ u v, Relation.ReflTransGen (Adj rows) u v

def edgeCount {n : ℕ} (rows : Rows n) : ℕ :=
  ((List.finRange n).map fun v => (rows v).length).sum

def addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) : Adjacency n :=
  let a := a.set e.1 (e.2 :: a.get e.1) e.1.isLt
  a.set e.2 (e.1 :: a.get e.2) e.2.isLt

def batchEdges {n : ℕ} (labels : Labels n) (batch : List (Edge n)) : List (Edge n) :=
  (List.finRange n |>.map fun v => (v, (labels.get v).getD v)) ++ batch

def buildAdj {n : ℕ} (edges : List (Edge n)) : Adjacency n :=
  edges.foldl addEdge (Vector.replicate n [])

/- Resource counters are ghost observations, erased when executing the algorithm.
The first component is the ordinary result, the second is the maximum number
of simultaneously live stack cells. Stack tails are shared and cursors point
into the adjacency lists. The recursion is a loop after erasure. -/
def walkTrace {n : ℕ} (a : Adjacency n) (root : Vertex n) :
    ℕ → List (List (Vertex n)) → Labels n → ℕ → (Labels n × ℕ) × ℕ
  | 0, s, l, w => ((l,w), s.length)
  | _ + 1, [], l, w => ((l,w), 0)
  | f + 1, [] :: s, l, w =>
    let t := walkTrace a root f s l (w+1)
    (t.1, max (s.length+1) t.2)
  | f + 1, (v :: vs) :: s, l, w =>
    let t := if l.get v = none then
        walkTrace a root f (a.get v :: vs :: s) (l.set v (some root) v.isLt) (w+1)
      else walkTrace a root f (vs :: s) l (w+1)
    (t.1, max (s.length+1) t.2)

def walk {n : ℕ} (a : Adjacency n) (r : Vertex n) (f : ℕ)
    (s : List (List (Vertex n))) (l : Labels n) (w : ℕ) :=
  (walkTrace a r f s l w).1

abbrev Survey (n : ℕ) := (Labels n × ℕ) × ℕ

def visitTrace {n : ℕ} (a : Adjacency n) (p : Survey n) (v : Vertex n) : Survey n :=
  let t := walkTrace a v (5*n+2) [[v]] p.1.1 p.1.2
  (t.1, max p.2 t.2)

/- The temporary graph only grows during construction, so its final incidence
count measures its peak. Reserve the entire batch arena through the traversal.
Charge three words per edge cell, two per incidence or cursor, two per optional
label, one per adjacency head. Four vertex lists cover enumeration and map/append
temporaries. The constant covers registers, list heads and the singleton root.
Input lists are borrowed. The preliminary scan below ensures n ≤ 2E+1 before allocating these structures. -/
def batchTrace {n : ℕ} (labels : Labels n) (batch : List (Edge n)) : Survey n :=
  let es := batchEdges labels batch
  let a := buildAdj es
  let t := (List.finRange n).foldl (visitTrace a) ((Vector.replicate n none, 0), 0)
  let incidences := ∑ u : Fin n, (a.get u).length
  (t.1, 32 + 13*n + 3*batch.length + 3*es.length + 2*incidences + 2*t.2)

def labelBatch {n : ℕ} (labels : Labels n) (batch : List (Edge n)) : Labels n × ℕ :=
  (batchTrace labels batch).1

structure State (n : ℕ) where
  labels : Labels n
  batch : List (Edge n)
  count : ℕ
  work : ℕ
  peak : ℕ

def flush {n : ℕ} (state : State n) : State n :=
  let result := batchTrace state.labels state.batch
  ⟨result.1.1, [], 0, state.work + 3 * n + state.count + result.1.2, max state.peak result.2⟩

def bufferEdge {n : ℕ} (state : State n) (e : Edge n) : State n :=
  ⟨state.labels, e :: state.batch, state.count + 1, state.work + 1,
    max state.peak (32 + 4*n + 3*(e :: state.batch).length)⟩

def readEdge {n : ℕ} (state : State n) (e : Edge n) : State n :=
  let state := bufferEdge state e
  if state.count = n then flush state else state

def run {n : ℕ} (rows : Rows n) : State n :=
  flush ((List.finRange n).foldl (fun state u =>
    (rows u).foldl (fun state v => readEdge state (u, v)) { state with work := state.work + 1 })
    ⟨Vector.replicate n none, [], 0, 0, 32 + 4*n⟩)

def answer {n : ℕ} (labels : Labels n) : Bool :=
  match n with
  | 0 => false
  | _ + 1 => (List.finRange _).all fun v => labels.get v == labels.get 0

/- First scan the read-only row stream, adding the lengths to an accumulator.
Compare the row count with twice that result plus one by walking the row
headers with a countdown, stopping at zero or end of input. Thus even on
very sparse inputs we need only sequential input cursors and O(E+1)-sized
integers. finRange in these two passes denotes streaming enumeration.
Time units are constant-size blocks of word operations. In a flush, 3n+b
covers star construction, insertion of n+b edges and vertex initialization
and iteration. Each walk transition is charged separately. -/
def tally {n : ℕ} (rows : Rows n) : ℕ :=
  (List.finRange n).foldl (fun k u => k + (rows u).length) 0

structure Report where
  connected : Bool
  work : ℕ
  peak : ℕ

def test {n : ℕ} (rows : Rows n) : Report :=
  let m := tally rows
  let scan := 2*n + m + 1
  if n ≤ 2*m + 1 then
    let s := run rows
    ⟨answer s.labels, scan + s.work + n, max 8 s.peak⟩
  else ⟨false, scan, 8⟩

theorem main : ∀ (n : ℕ) (rows : Rows n),
    ((test rows).connected = true ↔ WeaklyConnected rows) ∧
    (test rows).work ≤ 23 * (n + edgeCount rows + 1) ∧
    (test rows).peak ≤ 40 * (n + 1) ∧
    (test rows).peak ≤ 80 * (edgeCount rows + 1) := by
  sorry

end OMA.S_mo_209892_c2
