-- corrects: mo-304776-c2
import Mathlib

/-!
# Polynomial-time bijections of closed directed walks
Source: https://mathoverflow.net/questions/304776

The rank and unrank construction and its storage bound come from mo-304776-c2.
Here the construction also has a formal time bound in a bit-cost random-access
model. In this model addition, subtraction and comparison of unsigned binary
integers take linear work in the operand widths. Indexed storage holds the
adjacency matrix, the dynamic-programming table and the vertex word. The
instrumented algorithms count the work in their actual loops, with explicit
allowances for copying layers, accessing cells and processing vertex indices.
The resulting bound covers construction from the input graph, both directions
of conversion on individual walks, and the comparison of the two counts.

The walks have a distinguished initial vertex, as in the trace count. Repeated
vertices and edges are allowed. There is at most one edge per ordered pair,
and loops are allowed. Length zero includes one walk per vertex.
-/

namespace OMA.S_mo_304776_c3

abbrev Digraph (m : ℕ) := Fin m → Fin m → Bool
abbrev Word (m n : ℕ) := Fin (n + 1) → Fin m

variable {m l : ℕ}

def EndsAt (G : Digraph m) (z : Fin m) (n : ℕ) (p : Word m n) : Prop :=
  p (Fin.last n) = z ∧ ∀ i : Fin n, G (p i.castSucc) (p i.succ) = true

def Closed (G : Digraph m) (n : ℕ) := {p : Word m n // EndsAt G (p 0) n p}

def mass (w : Fin m → ℕ) : List (Fin m) → ℕ
  | [] => 0
  | x :: xs => w x + mass w xs

def offset (w : Fin m → ℕ) (x : Fin m) : List (Fin m) → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else w y + offset w x ys

def locate (w : Fin m → ℕ) : List (Fin m) → ℕ → Option (Fin m × ℕ)
  | [], _ => none
  | y :: ys, r => if r < w y then some (y, r) else locate w ys (r - w y)

abbrev Layer (m : ℕ) := Vector (Vector ℕ m) m
abbrev Table (m n : ℕ) := Vector (Layer m) (n + 1)

def entry (a : Layer m) (x z : Fin m) : ℕ := a[x.val][z.val]

def branch (G : Digraph m) (a : Layer m) (x z y : Fin m) : ℕ :=
  if G x y then entry a y z else 0

def step (G : Digraph m) (a : Layer m) : Layer m :=
  Vector.ofFn fun x => Vector.ofFn fun z => mass (branch G a x z) (List.finRange m)

def build (G : Digraph m) : (n : ℕ) → Table m n
  | 0 => Vector.ofFn fun _ => Vector.ofFn fun x => Vector.ofFn fun z => if x = z then 1 else 0
  | n + 1 =>
    let t := build G n
    t.push (step G t[n])

def tableBits (G : Digraph m) (n : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), ∑ x : Fin m, ∑ z : Fin m, ((entry (build G n)[i.val] x z).size + 1)

def starts (a : Layer m) (x : Fin m) : ℕ := entry a x x

def total (G : Digraph m) (n : ℕ) : ℕ :=
  mass (starts (build G n)[n]) (List.finRange m)

def rankTo (G : Digraph m) (z : Fin m) : (n : ℕ) → Table m n → Word m n → ℕ
  | 0, _, _ => 0
  | n + 1, t, p =>
    offset (branch G t[n] (p 0) z) (Fin.tail p 0) (List.finRange m) +
      rankTo G z n t.pop (Fin.tail p)

def readTo (G : Digraph m) (z : Fin m) :
    (n : ℕ) → Table m n → Fin m → ℕ → Option (Word m n)
  | 0, _, x, _ => some (fun _ => x)
  | n + 1, t, x, r =>
    (locate (branch G t[n] x z) (List.finRange m) r).bind fun yr =>
      (readTo G z n t.pop yr.1 yr.2).map fun q => Fin.cons (α := fun _ => Fin m) x q

def encode (G : Digraph m) (n : ℕ) (p : Word m n) : ℕ :=
  let t := build G n
  offset (starts t[n]) (p 0) (List.finRange m) + rankTo G (p 0) n t p

def decode (G : Digraph m) (n r : ℕ) : Option (Word m n) :=
  let t := build G n
  (locate (starts t[n]) (List.finRange m) r).bind fun xr => readTo G xr.1 n t xr.1 xr.2

def convertWalk (G : Digraph m) (H : Digraph l) (n : ℕ) (p : Word m n) :
    Option (Word l n) :=
  decode H n (encode G n p)

def Compact (G : Digraph m) (n : ℕ) : Prop :=
  tableBits G n ≤ (n + 1) * (m * (m * (m * n + 2))) ∧
  (total G n).size ≤ m * (n + 1) + 1 ∧
  ∃ e : Closed G n ≃ Fin (total G n), ∀ p : Closed G n,
    (e p).val = encode G n p.val ∧ decode G n (e p).val = some p.val

/-- A result paired with work. The counter measures the algorithm with the
measurement itself erased. -/
abbrev Run (α : Type) := α × ℕ

/-- Allowance for one binary addition, subtraction or comparison. -/
def arithmetic (a b : ℕ) : ℕ := 4 * (a.size + b.size + 1)

def arithmeticBound (b : ℕ) : ℕ := 4 * ((b + 1) + (b + 1) + 1)

def scanStep (c b : ℕ) : ℕ := c + 2 * arithmeticBound b

def massRun (c : ℕ) (w : Fin m → ℕ) : List (Fin m) → Run ℕ
  | [] => (0, c)
  | x :: xs =>
    let s := massRun c w xs
    let a := w x
    (a + s.1, s.2 + c + arithmetic a s.1)

def offsetRun (c : ℕ) (w : Fin m → ℕ) (x : Fin m) : List (Fin m) → Run ℕ
  | [] => (0, c)
  | y :: ys =>
    if x = y then (0, c) else
      let s := offsetRun c w x ys
      let a := w y
      (a + s.1, s.2 + c + arithmetic a s.1)

def locateRun (c : ℕ) (w : Fin m → ℕ) :
    List (Fin m) → ℕ → Run (Option (Fin m × ℕ))
  | [], _ => (none, c)
  | y :: ys, r =>
    let a := w y
    if r < a then (some (y, r), c + arithmetic r a) else
      let s := locateRun c w ys (r - a)
      (s.1, s.2 + c + arithmetic r a + arithmetic r a)

/-- Compute each entry once from the previous layer. The sum accounts for
the independent scans used to fill the layer. -/
def stepRun (G : Digraph m) (c : ℕ) (a : Layer m) : Run (Layer m) :=
  let scans : Vector (Vector (Run ℕ) m) m := Vector.ofFn fun x =>
    Vector.ofFn fun z => massRun c (branch G a x z) (List.finRange m)
  (Vector.ofFn fun x => Vector.ofFn fun z => (scans[x.val][z.val]).1,
    c + ∑ x : Fin m, ∑ z : Fin m, (scans[x.val][z.val]).2)

/-- The charge for the first level includes writing all its entries. The
charge at later levels also covers copying the stored table if needed. -/
def buildRun (G : Digraph m) (c : ℕ) : (n : ℕ) → Run (Table m n)
  | 0 => (Vector.ofFn fun _ => Vector.ofFn fun x =>
      Vector.ofFn fun z => if x = z then 1 else 0, c)
  | n + 1 =>
    let t := buildRun G c n
    let a := stepRun G c t.1[n]
    (t.1.push a.1, t.2 + a.2)

def rankRun (G : Digraph m) (c : ℕ) (z : Fin m) :
    (n : ℕ) → Table m n → Word m n → Run ℕ
  | 0, _, _ => (0, c)
  | n + 1, t, p =>
    let a := offsetRun c (branch G t[n] (p 0) z) (Fin.tail p 0) (List.finRange m)
    let s := rankRun G c z n t.pop (Fin.tail p)
    (a.1 + s.1, s.2 + a.2 + c + arithmetic a.1 s.1)

def readRun (G : Digraph m) (c : ℕ) (z : Fin m) :
    (n : ℕ) → Table m n → Fin m → ℕ → Run (Option (Word m n))
  | 0, _, x, _ => (some (fun _ => x), c)
  | n + 1, t, x, r =>
    let a := locateRun c (branch G t[n] x z) (List.finRange m) r
    match a.1 with
    | none => (none, a.2 + c)
    | some (y, s) =>
      let q := readRun G c z n t.pop y s
      (q.1.map (Fin.cons (α := fun _ => Fin m) x), q.2 + a.2 + c)

def countRun (G : Digraph m) (c n : ℕ) : Run ℕ :=
  let t := buildRun G c n
  let a := massRun c (starts t.1[n]) (List.finRange m)
  (a.1, t.2 + a.2 + c)

def encodeRun (G : Digraph m) (c n : ℕ) (p : Word m n) : Run ℕ :=
  let t := buildRun G c n
  let a := offsetRun c (starts t.1[n]) (p 0) (List.finRange m)
  let s := rankRun G c (p 0) n t.1 p
  (a.1 + s.1, t.2 + s.2 + a.2 + c + arithmetic a.1 s.1)

def decodeRun (G : Digraph m) (c n r : ℕ) : Run (Option (Word m n)) :=
  let t := buildRun G c n
  let a := locateRun c (starts t.1[n]) (List.finRange m) r
  match a.1 with
  | none => (none, t.2 + a.2 + c)
  | some (x, s) =>
    let q := readRun G c x n t.1 x s
    (q.1, t.2 + q.2 + a.2 + c)

/-- A structural allowance used at a scan step or a recursion level. The
first factor after 64 bounds the size of the arrays in cells, including the
walk, the vertex list and the adjacency matrix. The last factor bounds
bits per cell, including indices and addresses. This allows a full copy of
the arrays at a recursion level, and indexed reads and fixed-size bookkeeping
at each scan step. Size-dependent arithmetic on counts is charged separately. -/
def overhead (m n : ℕ) : ℕ :=
  64 * ((m + 1) * (m + 1) * (n + 2)) * (m * (n + 1) + m + n + 4)

def scanBound (m n : ℕ) : ℕ :=
  (m + 1) * scanStep (overhead m n) (m * (n + 1))

def buildBound (m n : ℕ) : ℕ :=
  (n + 1) * (overhead m n + m * m * scanBound m n)

def queryStep (m n : ℕ) : ℕ :=
  overhead m n + scanBound m n + arithmeticBound (m * (n + 1))

def graphBound (m n : ℕ) : ℕ :=
  buildBound m n + (n + 2) * queryStep m n

def convertRun (G : Digraph m) (H : Digraph l) (n : ℕ) (p : Word m n) :
    Run (Option (Word l n)) :=
  let a := encodeRun G (overhead m n) n p
  let b := decodeRun H (overhead l n) n a.1
  (b.1, a.2 + b.2 + overhead m n)

def compareRun (G : Digraph m) (H : Digraph l) (n : ℕ) : Run Bool :=
  let a := countRun G (overhead m n) n
  let b := countRun H (overhead l n) n
  (a.1 == b.1, a.2 + b.2 + arithmetic a.1 b.1 + overhead m n)

def pairBound (m l n : ℕ) : ℕ :=
  graphBound m n + graphBound l n +
    arithmeticBound ((m + l) * (n + 1)) + overhead m n

/-- Correctness and bit-work guarantees for building and querying the
representation. The decoding bound concerns indices in its domain. -/
def Efficient (G : Digraph m) (n : ℕ) : Prop :=
  (buildRun G (overhead m n) n).1 = build G n ∧
  (buildRun G (overhead m n) n).2 ≤ buildBound m n ∧
  (countRun G (overhead m n) n).1 = total G n ∧
  (countRun G (overhead m n) n).2 ≤ graphBound m n ∧
  (∀ p : Closed G n,
    (encodeRun G (overhead m n) n p.val).1 = encode G n p.val ∧
    (encodeRun G (overhead m n) n p.val).2 ≤ graphBound m n) ∧
  (∀ r < total G n,
    (decodeRun G (overhead m n) n r).1 = decode G n r ∧
    (decodeRun G (overhead m n) n r).2 ≤ graphBound m n)

theorem main : ∀ (m l : ℕ) (G : Digraph m) (H : Digraph l) (n : ℕ), n ≤ m →
    Compact G n ∧ Compact H n ∧ Efficient G n ∧ Efficient H n ∧
    ((compareRun G H n).1 = true ↔ Nat.card (Closed G n) = Nat.card (Closed H n)) ∧
    (compareRun G H n).2 ≤ pairBound m l n ∧
    ((compareRun G H n).1 = true →
      ∃ e : Closed G n ≃ Closed H n,
        (∀ p, (convertRun G H n p.val).1 = some (e p).val ∧
          (convertRun G H n p.val).2 ≤ pairBound m l n) ∧
        (∀ q, (convertRun H G n q.val).1 = some (e.symm q).val ∧
          (convertRun H G n q.val).2 ≤ pairBound l m n)) := by sorry

end OMA.S_mo_304776_c3
