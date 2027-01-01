-- corrects: mo-360793
import Mathlib

/-!
Automated rewriting of string diagrams in symmetric monoidal categories.
https://mathoverflow.net/questions/360793

Use finite directed acyclic port graphs. A wire is a colour and an identifier.
The two occurrences of a wire join its producer to its consumer. Boundary lists
and both port lists of each vertex are ordered, even for repeated colours.
A topological listing stores the vertices. Its order is not part of graph
identity. Crossings are wiring permutations, with no special swap vertices.
-/
namespace OMA.S_mo_360793_c2

abbrev Wire := Nat × Nat
abbrev Signature := List (List Nat × List Nat)

structure Vertex where
  op : Nat
  ins : List Wire
  outs : List Wire
  deriving DecidableEq

structure Net where
  dom : List Wire
  nodes : List Vertex
  cod : List Wire
  deriving DecidableEq

abbrev Rules := List (Net × Net)

def born (vs : List Vertex) := vs.flatMap Vertex.outs

def live (ws : List Wire) (vs : List Vertex) :=
  (ws ++ born vs).filter fun w => w ∉ vs.flatMap Vertex.ins

def ready (ws : List Wire) : List Vertex → Bool
  | [] => true
  | v :: vs => v.ins.all (fun w => w ∈ ws) && ready (ws ++ v.outs) vs

/-- Unique production, exactly one use, well-typed boxes and no feedback. -/
def valid (s : Signature) (x : Net) : Bool :=
  let src := x.dom ++ born x.nodes
  decide src.Nodup &&
  decide (src.Perm (x.nodes.flatMap Vertex.ins ++ x.cod)) &&
  ready x.dom x.nodes &&
  x.nodes.all fun v => s[v.op]? == some (v.ins.map Prod.fst, v.outs.map Prod.fst)

def parallel (s : Signature) (a b : Net) : Bool :=
  valid s a && valid s b && a.dom.map Prod.fst == b.dom.map Prod.fst &&
    a.cod.map Prod.fst == b.cod.map Prod.fst

/-- Simultaneous substitution acts identically away from the cut. -/
def substWire (xs ys : List Wire) (w : Wire) : Wire :=
  ((xs.zip ys).lookup w).getD w

def relabel (f : Wire → Wire) (v : Vertex) : Vertex :=
  ⟨v.op, v.ins.map f, v.outs.map f⟩

/-- Once vertices are paired, the ordered producer ports force the wire map. -/
def fits (a : Net) (i : List Wire) (m : List Vertex) : Bool :=
  let r := substWire (a.dom ++ born a.nodes) (i ++ born m)
  a.dom.map Prod.fst == i.map Prod.fst && a.dom.map r == i &&
    a.nodes.map (relabel r) == m

def boundary (a : Net) (i : List Wire) (m : List Vertex) :=
  a.cod.map (substWire (a.dom ++ born a.nodes) (i ++ born m))

/-- One common wire map must respect every port incidence. In a valid
host the selected sources are distinct, so this embeds the pattern. -/
def MatchPorts (a : Net) (i : List Wire) (m : List Vertex) (o : List Wire) : Prop :=
  a.dom.map Prod.fst = i.map Prod.fst ∧
  ∃ f : Wire → Wire, a.dom.map f = i ∧ a.nodes.map (relabel f) = m ∧ a.cod.map f = o

def Iso (x y : Net) : Prop :=
  ∃ m, List.Perm m x.nodes ∧ MatchPorts y x.dom m x.cod

def fresh (x b : Net) : List Wire :=
  let start := ((x.dom ++ born x.nodes).map Prod.snd).foldl max 0 + 1
  (born b.nodes).zipIdx start |>.map fun p => (p.1.1, p.2)

/-- Glue the new graph at its inputs and reconnect the old consumers at
the ordered output interface. This also handles rules with bare wires. -/
def splice (x b : Net) (p t : List Vertex) (i o : List Wire) : Net :=
  let f := substWire (b.dom ++ born b.nodes) (i ++ fresh x b)
  let g := substWire o (b.cod.map f)
  ⟨x.dom, p ++ b.nodes.map (relabel f) ++ t.map (relabel g), x.cod.map g⟩

def oriented (e : Rules) := e ++ e.map Prod.swap

/-- A convex occurrence admits a topological order with the redex in one
block. Unselected live wires cross the block as identities. The block is
listed in the pattern's order. No order is imposed on independent boxes
outside it beyond the data dependencies. -/
def Step (s : Signature) (e : Rules) (x y : Net) : Prop :=
  ∃ q ∈ oriented e, ∃ p m t i spare o,
    (p ++ m ++ t : List Vertex).Perm x.nodes ∧
    valid s ⟨x.dom, p ++ m ++ t, x.cod⟩ = true ∧
    (i ++ spare : List Wire).Perm (live x.dom p) ∧
    MatchPorts q.1 i m o ∧
    y = splice x q.2 p t i o

def Trace (s : Signature) (e : Rules) (goal : Net) : Net → List Net → Prop
  | x, [] => Iso x goal
  | x, y :: ys => Step s e x y ∧ Trace s e goal y ys

def cuts {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (cuts xs).map (fun z => (x :: z.1, z.2))

def same (x y : Net) : Bool :=
  x.nodes.permutations.any fun m => fits y x.dom m && boundary y x.dom m == x.cod

def moves (s : Signature) (e : Rules) (x : Net) : List Net := do
  let q ← oriented e
  guard (parallel s q.1 q.2)
  let vs ← x.nodes.permutations
  guard (valid s ⟨x.dom, vs, x.cod⟩)
  let (p, rest) ← cuts vs
  let (m, t) ← cuts rest
  let ws ← (live x.dom p).permutations
  let (i, _) ← cuts ws
  guard (fits q.1 i m)
  pure (splice x q.2 p t i (boundary q.1 i m))

/-- Enumerate forward paths of exactly n replacements, stopping modulo
port graph isomorphism. Increasing n gives a semi-decision procedure. -/
def search (s : Signature) (e : Rules) (goal : Net) : Nat → Net → List (List Net)
  | 0, x => if same x goal then [[]] else []
  | n+1, x => (moves s e x).flatMap fun y =>
      (search s e goal n y).map (List.cons y)

theorem main : ∀ (s : Signature) (e : Rules) (x goal : Net),
    parallel s x goal = true →
    (∀ q ∈ e, parallel s q.1 q.2 = true) →
    ∀ (n : Nat) (path : List Net),
      path ∈ search s e goal n x ↔ path.length = n ∧ Trace s e goal x path := by sorry

end OMA.S_mo_360793_c2
