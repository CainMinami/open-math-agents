-- corrects: mo-428212
import Mathlib

/-!
# Perfect matching decomposition in polynomial time

MathOverflow 428212, https://mathoverflow.net/questions/428212

The two parts are explicitly numbered. The input is a list of distinct edges in
arbitrary order and the common degree d. A color table represents the output
by assigning each input edge to one of the d matchings. No matching oracle is
used. Insert edges one at a time, interchanging two colors along an alternating
path before each insertion.

We count serial work on a word RAM with eager finite tables. Sets use bit
tables, and a function returned by tabulate denotes a materialized array.
A sweep costs one setup unit and one unit per index visited, including on
failed tests. Its body here performs a bounded number of word comparisons,
table accesses and writes. The counter measures these loop iterations and
constant-size operations up to a fixed factor, not Lean evaluator reductions.
Indices, colors and addresses need only logarithmically many bits. The sets
of processed edges and reached rows are updated in place or copied as part
of the corresponding table sweeps.

For the follow-up we compare worst-case work of this algorithm with and
without vertex transitivity at fixed equal part sizes. This makes no claim
about optimal time over all possible algorithms.
-/

namespace OMA.S_mo_428212_c2

abbrev Edge (n m : ℕ) := Fin n × Fin m

variable {n m : ℕ}

def fiber {α : Type} [DecidableEq α] (s : Finset (Edge n m))
    (p : Edge n m → α) (x : α) : Finset (Edge n m) :=
  s.filter fun e => p e = x

def Regular (s : Finset (Edge n m)) (d : ℕ) : Prop :=
  (∀ i, (fiber s Prod.fst i).card = d) ∧ (∀ j, (fiber s Prod.snd j).card = d)

def Decomposition (s : Finset (Edge n m)) (d : ℕ) (c : Edge n m → ℕ) : Prop :=
  (∀ e ∈ s, c e < d) ∧
  ∀ k < d, (∀ i, ∃! e, e ∈ s ∧ e.1 = i ∧ c e = k) ∧
           (∀ j, ∃! e, e ∈ s ∧ e.2 = j ∧ c e = k)

structure Counted (α : Type) where
  val : α
  work : ℕ

def seqWork {α β : Type} (u : Counted α) (f : α → Counted β) : Counted β :=
  let v := f u.val
  ⟨v.val, u.work + v.work⟩

/-- Visit the entire domain, conditionally marking output indices. -/
def gather {α β : Type} [Fintype α] [DecidableEq β] (seed : Finset β)
    (p : α → Prop) [DecidablePred p] (f : α → β) : Counted (Finset β) :=
  ⟨seed ∪ ((Finset.univ.filter p).image f), Fintype.card α + 1⟩

/-- Two palette sweeps, to mark gaps and to select the first one.
The sentinel d makes the procedure total even on malformed inputs. -/
def gap (d : ℕ) (used : Finset ℕ) : Counted ℕ :=
  ⟨(insert d (Finset.range d \ used)).min' (Finset.insert_nonempty _ _), 2 * (d + 1)⟩

def missing {α : Type} [DecidableEq α] (s : Finset (Edge n m)) (c : Edge n m → ℕ)
    (d : ℕ) (p : Edge n m → α) (x : α) : Counted ℕ :=
  seqWork (gather ∅ (fun e => e ∈ s ∧ p e = x) c) (gap d)

/-- One simultaneous expansion from rows along a b-edge and back along an a-edge. -/
def expand (s : Finset (Edge n m)) (c : Edge n m → ℕ) (a b : ℕ)
    (r : Finset (Fin n)) : Counted (Finset (Fin n)) :=
  gather r (fun t : Fin n × Fin m × Fin n =>
    t.1 ∈ r ∧ (t.1, t.2.1) ∈ s ∧ c (t.1, t.2.1) = b ∧
    (t.2.2, t.2.1) ∈ s ∧ c (t.2.2, t.2.1) = a) (fun t => t.2.2)

def reach (s : Finset (Edge n m)) (c : Edge n m → ℕ) (a b : ℕ) (x : Fin n) :
    ℕ → Counted (Finset (Fin n))
  | 0 => ⟨{x}, n + 1⟩
  | k + 1 => seqWork (reach s c a b x k) (expand s c a b)

def tabulate (f : Edge n m → ℕ) : Counted (Edge n m → ℕ) :=
  ⟨f, Fintype.card (Edge n m) + 1⟩

def recolor (c : Edge n m → ℕ) (a b : ℕ) (r : Finset (Fin n)) (e : Edge n m) : ℕ :=
  if e.1 ∈ r then Equiv.swap a b (c e) else c e

abbrev State (n m : ℕ) := Finset (Edge n m) × (Edge n m → ℕ)

def addEdge (d : ℕ) (e : Edge n m) (st : State n m) : Counted (State n m) :=
  seqWork (missing st.1 st.2 d Prod.fst e.1) fun a =>
  seqWork (missing st.1 st.2 d Prod.snd e.2) fun b =>
  seqWork (reach st.1 st.2 a b e.1 n) fun r =>
  seqWork (tabulate fun f => if f = e then b else recolor st.2 a b r f) fun c =>
  ⟨(insert e st.1, c), 1⟩

def solve (d : ℕ) : List (Edge n m) → Counted (State n m)
  | [] => seqWork (tabulate fun _ => 0) fun c => ⟨(∅, c), 1⟩
  | e :: es => seqWork (solve d es) (addEdge d e)

/-- Polynomial in the numbers of explicitly listed vertices. -/
def budget (n m : ℕ) : ℕ :=
  (n*m + 1 + 1) + n*m * (2 * (n*m + 1 + 2 * (n+m + 1)) +
    (n + 1 + n * (n * (m*n) + 1)) + (n*m + 1) + 1)

def adjacent (s : Finset (Edge n n)) (u v : Bool × Fin n) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ (u.2, v.2) ∈ s) ∨
  (u.1 = true ∧ v.1 = false ∧ (v.2, u.2) ∈ s)

def TransitiveGraph (s : Finset (Edge n n)) : Prop :=
  ∀ u v : Bool × Fin n, ∃ σ : Equiv.Perm (Bool × Fin n), σ u = v ∧
    ∀ x y, adjacent s (σ x) (σ y) ↔ adjacent s x y

theorem main :
    (∀ (n m d : ℕ) (es : List (Edge n m)), es.Nodup → Regular es.toFinset d →
      Decomposition es.toFinset d (solve d es).val.2 ∧ (solve d es).work ≤ budget n m) ∧
    (∀ n : ℕ, ∃ xs : List (Edge n n), xs.Nodup ∧ Regular xs.toFinset n ∧
      TransitiveGraph xs.toFinset ∧
      ∀ (d : ℕ) (ys : List (Edge n n)), ys.Nodup → Regular ys.toFinset d →
        (solve d ys).work ≤ (solve n xs).work) := by sorry

end OMA.S_mo_428212_c2
