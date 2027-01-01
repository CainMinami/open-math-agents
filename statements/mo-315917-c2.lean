-- corrects: mo-315917
import Mathlib

/-!
MathOverflow 315917, J Bausch. Generate by adjoining one vertex to each
representative of the preceding order. Keep disconnected intermediate graphs
so deletion of a fixed vertex always works. The first surviving candidate is
the canonical representative in this generation order. Flood its entire orbit
using transpositions and local complements, expanding only newly seen states.
The bound concerns candidate generation, not total running time.
-/
namespace OMA.S_mo_315917_c2

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
variable {n : ℕ}

def Simple (g : Graph n) : Prop :=
  (∀ i, g i i = false) ∧ ∀ i j, g i j = g j i

/-- Nonempty, with no nonconstant two-colouring constant along every edge. -/
def Connected (g : Graph n) : Prop :=
  0 < n ∧ ∀ c : Fin n → Bool, (∀ i j, g i j = true → c i = c j) → ∀ i j, c i = c j

def lc (v : Fin n) (g : Graph n) : Graph n := fun i j =>
  if i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ g v i = true ∧ g v j = true then !(g i j) else g i j

def relabel (p : Equiv.Perm (Fin n)) (g : Graph n) : Graph n :=
  fun i j => g (p i) (p j)

inductive Move : Graph n → Graph n → Prop
  | localComp (g : Graph n) (v : Fin n) : Move g (lc v g)
  | iso (g : Graph n) (p : Equiv.Perm (Fin n)) : Move g (relabel p g)

def Same (g h : Graph n) := Relation.EqvGen Move g h

def neighbors (g : Graph n) : Finset (Graph n) :=
  (Finset.univ.image fun v => lc v g) ∪
  (Finset.univ.image fun ij : Fin n × Fin n => relabel (Equiv.swap ij.1 ij.2) g)

def flood : ℕ → Finset (Graph n) → Finset (Graph n) → Finset (Graph n)
  | 0, seen, _ => seen
  | k+1, seen, front =>
    let fresh := front.biUnion neighbors \ seen
    if fresh = ∅ then seen else flood k (seen ∪ fresh) fresh

def orbit (g : Graph n) := flood (2 ^ (n*n)) {g} {g}

def sieve : ℕ → List (Graph n) → List (Graph n)
  | 0, _ => []
  | _+1, [] => []
  | k+1, g :: gs =>
    let block := orbit g
    g :: sieve k (gs.filter fun h => decide (h ∉ block))

def bits : (m : ℕ) → List (Fin m → Bool)
  | 0 => [fun _ => false]
  | m+1 => (bits m).flatMap fun b => [Fin.cons false b, Fin.cons true b]

def extend (g : Graph n) (b : Fin n → Bool) : Graph (n+1) :=
  Fin.cons (Fin.cons false b) (fun i => Fin.cons (b i) (g i))

def candidates (gs : List (Graph n)) :=
  gs.flatMap fun g => (bits n).map (extend g)

def reps : (m : ℕ) → List (Graph m)
  | 0 => [fun _ _ => false]
  | m+1 =>
    let xs := candidates (reps m)
    sieve xs.length xs

def generate (m : ℕ) :=
  (reps m).filter fun g => (@decide (Connected g) (by unfold Connected; infer_instance))

theorem main : ∀ n : ℕ,
    (∀ g ∈ generate n, Simple g ∧ Connected g) ∧
    (generate n).Pairwise (fun g h => ¬ Same g h) ∧
    (∀ g : Graph n, Simple g → Connected g → ∃! h, h ∈ generate n ∧ Same g h) ∧
    (∀ g h : Graph n, h ∈ orbit g ↔ Same g h) ∧
    (candidates (reps n)).length = (reps n).length * 2^n := by sorry

end OMA.S_mo_315917_c2
