-- corrects: arxiv-2302.07694
import Mathlib

namespace OMA.S_arxiv_2302_07694_c2

/-!
We use English rows, read bottom to top and left to right. A descent
occurs when the next letter appears earlier. The stable skeleton merges
all parallel arrows in each direction separately (arXiv:2302.07694, §4).
For its exact edge rule we use Brauner–Corteel–Daugherty–Schilling,
arXiv:2503.14782, Remark 3.6, Theorem 3.9 and (3.3). The two increasing
blocks of an odd interval must bracket completely except for one lower
letter u. Restandardizing after raising u cycles the values u through u+m.
The vertex indices in level refer to the filtered list of standard tableaux.
-/

abbrev Word := List Nat

def partition (shape : List Nat) : Prop :=
  shape.Pairwise (· ≥ ·) ∧ ∀ r ∈ shape, 0 < r

/-- Enumerate standard tableaux by removing the corner containing the largest entry. -/
def fillings : Nat → List Nat → List (List (List Nat))
  | 0, shape => [shape.map (fun _ => [])]
  | n+1, shape => (List.range shape.length).flatMap fun i =>
      let r := shape[i]?.getD 0
      if r > shape[i+1]?.getD 0 then
        (fillings n (shape.set i (r-1))).map fun t => t.modify i (· ++ [n+1])
      else []

def rowWords (shape : List Nat) : List Word :=
  (fillings shape.sum shape).map fun t => t.reverse.flatten

def parts (w : Word) : Nat :=
  if w.isEmpty then 0 else 1 + ((List.range (w.length-1)).filter fun j =>
    w.idxOf (j+2) < w.idxOf (j+1)).length

/-- Cancel each upper letter against the next available lower letter in the interval. -/
def unpaired (mid : Nat) (letters : Word) : Nat × List Nat :=
  letters.foldl (fun (st : Nat × List Nat) x =>
    if x > mid then (st.1+1, st.2)
    else if st.1 > 0 then (st.1-1, st.2) else (0, x :: st.2)) (0, [])

/-- The Dyck interval move of Brauner, Corteel, Daugherty and Schilling. -/
def intervalMove (w : Word) (a m : Nat) : Option Word := do
  let sub := w.filter fun x => a ≤ x && x ≤ a + 2*m
  let lo := sub.filter (· ≤ a+m)
  let hi := sub.filter (· > a+m)
  guard (0 < m ∧ a + 2*m ≤ w.length ∧ lo.Pairwise (· < ·) ∧ hi.Pairwise (· < ·))
  let (0, [u]) := unpaired (a+m) sub | none
  return w.map fun x => if x = u then u+m else if u < x && x ≤ u+m then x-1 else x

def successors (w : Word) : List Word :=
  (List.range w.length).flatMap fun j =>
    (List.range ((w.length-(j+1))/2)).filterMap fun k => intervalMove w (j+1) (k+1)

def multiplicity (w v : Word) : Nat :=
  ((successors w).contains v).toNat + ((successors v).contains w).toNat

/-- One elementary dual equivalence of color i swaps i with the farther neighbor. -/
def dualMove (w : Word) (i : Nat) : Word :=
  let a := w.idxOf (i-1)
  let b := w.idxOf i
  let c := w.idxOf (i+1)
  if min a c < b && b < max a c then w else
    let j := if Nat.dist a b > Nat.dist c b then i-1 else i+1
    w.map fun x => if x = i then j else if x = j then i else x

def dualCount (w v : Word) : Nat :=
  ((List.range (w.length-2)).filter fun k => dualMove w (k+2) == v).length

def dualComparison (shape : List Nat) : Prop :=
  ∀ w ∈ rowWords shape, ∀ v ∈ rowWords shape, w ≠ v →
    let r := dualCount w v
    let k := multiplicity w v
    (0 < r → r = k) ∧ (1 < k → r = k)

structure Graph where
  size : Nat
  arcs : List (Nat × Nat)
  deriving DecidableEq, Repr

def level (shape : List Nat) (s : Nat) : Graph :=
  let ws := (rowWords shape).filter (fun w => parts w == s)
  let es := ws.zipIdx.flatMap fun (w, i) =>
    let succ := successors w
    ws.zipIdx.filterMap fun (v, j) => if succ.contains v then some (i,j) else none
  ⟨ws.length, es⟩

def adjacent (g : Graph) (x y : Nat) : Bool :=
  g.arcs.contains (x,y) || g.arcs.contains (y,x)

def component (g : Graph) (v : Nat) : List Nat :=
  (List.range g.size).foldl (fun c _ => (List.range g.size).filter fun x =>
    c.contains x || c.any (adjacent g x)) [v]

def leaves (g : Graph) (c : List Nat) : List Nat :=
  c.filter fun x => (c.filter (adjacent g x)).length == 1

/-- A finite connected simple graph is a path iff it has maximum degree
two and two leaves (singletons are allowed as paths of length zero). -/
def chain (g : Graph) (c : List Nat) : Prop :=
  c.length ≤ 1 ∨ ((leaves g c).length = 2 ∧
    ∀ x ∈ c, (c.filter (adjacent g x)).length ≤ 2)

/-- A simple even cycle specified by its vertices and a choice of edges.
Connected and 2-regular allows chords in the ambient skeleton. -/
def evenRing (g : Graph) (core : List Nat) (r : Graph) (vs : List Nat) : Prop :=
  4 ≤ vs.length ∧ Even vs.length ∧ vs.Nodup ∧
  (∀ x ∈ vs, x ∈ core ∧ x < r.size ∧
    (vs.filter (adjacent r x)).length = 2 ∧ ∀ y ∈ vs, y ∈ component r x) ∧
  ∀ e ∈ r.arcs, e.1 ∈ vs ∧ e.2 ∈ vs ∧ e.1 ≠ e.2 ∧ adjacent g e.1 e.2 = true

/-- Figure 4(a) allows cycles to overlap. The union must cover the
vertices and edges remaining after removal of the optional pendant pair. -/
def rings (g : Graph) (c : List Nat) : Prop :=
  let ends := leaves g c
  let core := c.filter fun x => !ends.contains x
  (ends = [] ∨ (ends.length = 2 ∧ ∃ a ∈ ends, ∃ b ∈ ends, a ≠ b ∧
    (∀ x ∈ c, (x,a) ∉ g.arcs) ∧ ∀ x ∈ c, (b,x) ∉ g.arcs)) ∧
  core ≠ [] ∧
  (∀ x ∈ core, ∃ r vs, evenRing g core r vs ∧ x ∈ vs) ∧
  ∀ x ∈ core, ∀ y ∈ core, adjacent g x y = true →
    ∃ r vs, evenRing g core r vs ∧ adjacent r x y = true

/-- Conjecture 4.10, first sentence. Components are taken after forgetting
directions. The three alternatives apply to the whole induced graph. -/
def classified (g : Graph) : Prop :=
  (∀ i < g.size, (component g i).length = 1) ∨
  (∀ i < g.size, chain g (component g i)) ∨
  (∀ i < g.size, rings g (component g i))

/-- Maas-Gariépy, Conjectures 5.3 and 4.10, including both multiplicity claims. -/
theorem main : ∀ shape : List Nat, partition shape →
    dualComparison shape ∧ (∀ s : Nat, classified (level shape s)) ∧
    (∀ w ∈ rowWords shape, ∀ v ∈ rowWords shape, 1 < multiplicity w v → parts w ≠ parts v) := by
  sorry

end OMA.S_arxiv_2302_07694_c2

