-- corrects: mo-237308
import Mathlib

/-!
MathOverflow 237308, https://mathoverflow.net/questions/237308

We answer the space alternative for checking the Mertens bound on the entire
initial interval, with essentially linear time. We trade logarithmic factors
of time for space. No table of primes is needed. Strike multiples of *every*
d in increasing order, dividing only when d still divides the residual.
Nonprime candidates will never divide a live residual.

Cost model as in the question, with constant-size integers. These recurrences
specify imperative counted loops, using extensional arrays (one indexed read
or overwrite costs constant time). Each successor runs the previous iterations
first, then mutates the current state. No history is kept. Work counts loop
iterations including the nested loops, each with bounded scalar overhead.
Space counts peak scratch words plus a constant allowance for scalar registers.
The single two-word-per-entry buffer is reused for each block. The statement
even allows a logarithmic factor on the word count in the little-o bound.
-/

namespace OMA.S_mo_237308_c2

def mertens (x : ℕ) : ℤ :=
  ∑ i ∈ Finset.range x, ArithmeticFunction.moebius (i + 1)

abbrev Cell := ℕ × ℤ
abbrev Buffer (b : ℕ) := Fin b → Cell

def strip (d : ℕ) (c : Cell) : Cell :=
  if d ∣ c.1 then
    if d ∣ c.1 / d then (1, 0) else (c.1 / d, -c.2)
  else c

def finish (c : Cell) : ℤ := if c.1 = 1 then c.2 else -c.2

/-- In the block (a,a+b], visit the k-th multiple after a (zero based). -/
def strike {b : ℕ} (a d k : ℕ) (v : Buffer b) : Buffer b :=
  let n := (a / d + k + 1) * d
  if h : n - (a + 1) < b then
    let i : Fin b := ⟨n - (a + 1), h⟩
    Function.update v i (strip d (v i))
  else v

def sweep {b : ℕ} (a d : ℕ) (v : Buffer b) : ℕ → Buffer b
  | 0 => v
  | k + 1 => strike a d k (sweep a d v k)

/-- Buffer and work. Initialization takes b iterations. Each round charges
one for starting a divisor and one per scheduled strike, including misses. -/
def sieve (a b : ℕ) : ℕ → Buffer b × ℕ
  | 0 => (fun i => (a + 1 + i.val, 1), b)
  | j + 1 =>
    let prev := sieve a b j
    let d := j + 2
    let count := b / d + 1
    (sweep a d prev.1 count, prev.2 + (count + 1))

abbrev State := ℤ × Bool

/-- Incorporate exactly the in-range entries in increasing order. -/
def scan {b : ℕ} (X a : ℕ) (v : Buffer b) (s : State) : ℕ → State
  | 0 => s
  | j + 1 =>
    let prev := scan X a v s j
    let n := a + 1 + j
    if h : j < b then
      if n ≤ X then
        let z := prev.1 + finish (v ⟨j, h⟩)
        (z, prev.2 && decide (z * z ≤ (n : ℤ)))
      else prev
    else prev

structure Report where
  state : State
  work : ℕ
  space : ℕ

/-- One more block charges its sieve, b scan steps and one block step.
Allow D+1 trials for integer square root and L divisions for binary length. -/
def blocks (X b D L : ℕ) : ℕ → Report
  | 0 => ⟨(0, true), D + 1 + L, 32⟩
  | k + 1 =>
    let prev := blocks X b D L k
    let a := k * b
    let t := sieve a b D
    ⟨scan X a t.1 prev.state b, prev.work + (t.2 + b + 1),
      max prev.space (32 + 2 * b)⟩

def digits (X : ℕ) : ℕ := Nat.log 2 (Nat.sqrt X) + 1

def checkAll (X : ℕ) : Report :=
  let D := Nat.sqrt X
  let L := digits X
  let b := D / L ^ 2 + 1
  blocks X b D L (X / b + 1)

/-- Exact integer form of |M(n)| ≤ √n for every n ≤ X, including the
endpoint. The time bound is O(X log² X), and even L times peak space
is o(√X), expressed with arbitrary natural multipliers. -/
theorem main :
    (∀ X : ℕ, ((checkAll X).state.2 = true ↔
      ∀ n ≤ X, (mertens n) ^ 2 ≤ (n : ℤ))) ∧
    (∀ X : ℕ, (checkAll X).work ≤ 32 * (X + 1) * digits X ^ 2) ∧
    (∀ K : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      K * digits X * (checkAll X).space ≤ Nat.sqrt X) := by sorry

end OMA.S_mo_237308_c2
