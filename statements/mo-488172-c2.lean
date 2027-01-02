-- corrects: mo-488172
import Mathlib

/-!
# Loop distribution for random Celtic tilings

MathOverflow 488172, programjames. The port model and square indexing follow
mo-488172 (strickvl). A tile chooses a uniform perfect matching independently.
The initial wiring pairs opposite ports across seams and exposed ports to
rim terminals. Splicing contracts a strand and counts a loop when its ends
are already joined. As in the polygon example, close the induced boundary
matching by the cyclic successor and count its cycles, plus internal loops.

The forward table stores one polynomial per distinct remaining wiring.
Its exponent counts completed loops. At a cut only unprocessed ports
whose partners were processed can distinguish table keys. The bound
below applies at every prefix, even for tiles of different sizes.
For the row-major square scan the last bound is exp(O(n log n))
distinct wirings per step, compared to 3^(n²) complete routings.
-/

namespace OMA.S_mo_488172_c2

namespace CelticTransfer
noncomputable section
open Finset Polynomial

abbrev Wiring (α : Type) := α → α

def splice {α : Type} [DecidableEq α] (w : Wiring α) (p : α × α) : Wiring α :=
  fun i => if i=p.1 then p.1 else if i=p.2 then p.2 else
    if w i=p.1 then w p.2 else if w i=p.2 then w p.1 else w i

def install {α : Type} [DecidableEq α] (w : Wiring α) : List (α × α) → ℕ × Wiring α
  | [] => (0,w)
  | p :: ps =>
    let r := install (splice w p) ps
    ((if w p.1=p.2 then 1 else 0)+r.1,r.2)

def pairingsAux {α : Type} [DecidableEq α] : ℕ → List α → List (List (α × α))
  | 0, _ => []
  | _+1, [] => [[]]
  | k+1, a::xs => xs.flatMap fun b => (pairingsAux k (xs.erase b)).map ((a,b) :: ·)

def pairings {α : Type} [DecidableEq α] (ports : List α) :=
  pairingsAux (ports.length+1) ports

def matchingCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*matchingCount n

def boundaryCount {α : Type} (boundary : Finset α) (outer : α → α) (w : Wiring α) : ℕ :=
  Nat.card (Quot (fun i j : ↥boundary => j.val = outer (w i.val)))

def configurations {α : Type} [DecidableEq α] : List (List α) → List (List (List (α × α)))
  | [] => [[]]
  | t::ts => (pairings t).flatMap (fun p => (configurations ts).map (p :: ·))

def score {α : Type} [DecidableEq α] (boundary : Finset α) (outer : α→α)
    (w : Wiring α) : List (List (α × α)) → ℕ
  | [] => boundaryCount boundary outer w
  | p::ps =>
    let r := install w p
    r.1 + score boundary outer r.2 ps


abbrev Table (α : Type) := Wiring α →₀ ℕ[X]

variable {α : Type} [DecidableEq α]

def step (d : Table α) (t : List α) : Table α :=
  d.sum fun w f => ((pairings t).map fun p =>
    let r := install w p
    Finsupp.single r.2 (f * X^r.1)).sum

def table (w : Wiring α) (ts : List (List α)) : Table α :=
  ts.foldl step (Finsupp.single w 1)

def law (b : Finset α) (γ w : Wiring α) (ts : List (List α)) : ℕ[X] :=
  (table w ts).sum fun u f => f * X^(boundaryCount b γ u)

def frontier [Fintype α] (w : Wiring α) (ts : List (List α)) : Finset α :=
  univ.filter fun i => i ∉ ts.flatten ∧ w i ∈ ts.flatten

end
end CelticTransfer

namespace CelticSquare
noncomputable section
open CelticTransfer Finset

inductive Side | north | east | south | west
  deriving DecidableEq

open Side

def sideIndex : Side ≃ Fin 4 where
  toFun | north => 0 | east => 1 | south => 2 | west => 3
  invFun := ![north,east,south,west]
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Side := Fintype.ofEquiv (Fin 4) sideIndex.symm

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev Terminal (n : ℕ) := Side × Fin n

abbrev Port (n : ℕ) := (Cell n × Side) ⊕ Terminal n

def tilePort {n : ℕ} (r c : Fin n) (d : Side) : Port n := .inl ((r,c),d)

def rim {n : ℕ} (d : Side) (i : Fin n) : Port n := .inr (d,i)

def first {n : ℕ} (i : Fin n) : Fin n := ⟨0, by have := i.isLt; omega⟩

def last {n : ℕ} (i : Fin n) : Fin n := (first i).rev

def prev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩

def next {n : ℕ} (i : Fin n) (h : i.val+1<n) : Fin n := ⟨i.val+1,h⟩

def initial {n : ℕ} : Port n → Port n
  | .inl ((r,c),.north) => if r.val=0 then rim north c else tilePort (prev r) c south
  | .inl ((r,c),.east) => if h : c.val+1<n then tilePort r (next c h) west else rim east r
  | .inl ((r,c),.south) => if h : r.val+1<n then tilePort (next r h) c north else rim south c.rev
  | .inl ((r,c),.west) => if c.val=0 then rim west r.rev else tilePort r (prev c) east
  | .inr (.north,i) => tilePort (first i) i north
  | .inr (.east,i) => tilePort i (last i) east
  | .inr (.south,i) => tilePort (last i) i.rev south
  | .inr (.west,i) => tilePort i.rev (first i) west

def nextSide : Side → Side
  | north => east | east => south | south => west | west => north

def advance {n : ℕ} (p : Terminal n) : Terminal n :=
  if h : p.2.val+1<n then (p.1,next p.2 h) else (nextSide p.1,first p.2)

def outer {n : ℕ} : Port n → Port n
  | .inl p => .inl p
  | .inr p => .inr (advance p)

def boundary (n : ℕ) : Finset (Port n) := Finset.univ.map Function.Embedding.inr

def tile {n : ℕ} (r c : Fin n) : List (Port n) :=
  [tilePort r c north,tilePort r c east,tilePort r c south,tilePort r c west]

def tiles (n : ℕ) : List (List (Port n)) :=
  List.ofFn fun j : Fin (n*n) =>
    let rc : Cell n := finProdFinEquiv.symm j
    tile rc.1 rc.2


def distribution (n : ℕ) := law (boundary n) outer initial (tiles n)

end
end CelticSquare

open CelticTransfer CelticSquare

theorem main :
    (∀ n g : ℕ,
      (((configurations (tiles n)).filter (fun ps =>
        score (boundary n) outer initial ps = g)).length : ℚ) /
        (configurations (tiles n)).length =
      ((distribution n).coeff g : ℚ) / 3^(n*n)) ∧
    (∀ n, (distribution n).eval 1 = 3^(n*n)) ∧
    (∀ {α : Type} [DecidableEq α] (b : Finset α) (γ w : Wiring α)
        (ts : List (List α)) (g : ℕ),
      (law b γ w ts).coeff g =
        ((configurations ts).filter (fun ps => score b γ w ps = g)).length ∧
      (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod) ∧
    (∀ {α : Type} [DecidableEq α] [Fintype α] (w : Wiring α) (ts : List (List α)),
      (table w ts).support.card ≤ Fintype.card α ^ (frontier w ts).card) ∧
    (∀ n k : ℕ, (table initial ((tiles n).take k)).support.card ≤
      (4*n*n + 4*n) ^ (8*n)) := by sorry

end OMA.S_mo_488172_c2
