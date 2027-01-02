-- corrects: mo-261128-c2
import Mathlib

/-!
# NP-hardness of finding the largest triangular submatrix in binary matrices

Source: https://mathoverflow.net/questions/261128

Given a 0/1 matrix `A`, a `k × k` submatrix `A([r₁, ..., rₖ], [c₁, ..., cₖ])` formed by distinct
rows `r₁, ..., rₖ` and distinct columns `c₁, ..., cₖ` (in arbitrary order, not necessarily
contiguous or monotone) is called *triangular* if all entries on its main diagonal (or on its
anti-diagonal) equal `1` and all entries strictly on one side of that diagonal (below or above)
equal `0`. The MathOverflow question asks for an (efficient) algorithm to find a largest triangular
submatrix of a given 0/1 matrix, or a proof that the problem is computationally hard.

What was missing in prior editions:
- `mo-261128` verified only two explicit submatrices of one `6 × 6` example matrix.
- `mo-261128-c2` faithfully encoded triangular submatrices (reused below as `triangular`) and proved
  correctness of an exponential brute-force enumeration algorithm, but omitted any running-time
  bound, efficiency requirement, or computational hardness proof.

This edition settles the algorithmic question negatively by proving NP-hardness of the threshold
decision problem (whether an `m × n` binary matrix `A` contains a triangular submatrix of order at
least `k`, equivalently whether the largest triangular submatrix has order at least `k`, which is
equivalent to maximum uniquely restricted matching in bipartite graphs). Specifically, `main`
establishes a deterministic polynomial-time many-one reduction from 3-SAT (`ThreeCNF`) to
`HasTriangularAtLeast`. Consequently, unless `P = NP`, no polynomial-time algorithm can decide
the maximum triangular submatrix order or find a largest triangular submatrix.

Complexity model and encodings:
- Polynomial-time computability (`PolyTime`) uses Mathlib's `Turing.TM2ComputableInPolyTime`
  restricted to machines whose stack alphabets are finite on every stack.
- A 3-CNF formula `φ` is encoded in standard self-delimiting binary (`encodeThreeCNF`):
  `φ.numVars` in binary (`delimit (Nat.bits n)`), followed by each clause's three literals
  (polarity bit plus binary variable index).
- A matrix decision instance `(m, n, k, A)` with `k ≤ min m n` is encoded explicitly
  (`encodeTriInstance`) by unary `m`, `n`, `k` followed by all `m * n` matrix bits in row-major
  order. Since `k ≤ min m n`, the encoding length is `Θ(m * n + m + n)`, linear in the explicit
  matrix representation. Both encodings are injective.

The four-variant predicate `triangular` is adapted from `mo-261128-c2`.
-/

namespace OMA.S_mo_261128_c3

/-- A literal in a 3-CNF formula: a variable index and a polarity (`true` for positive,
`false` for negated). -/
structure Literal where
  var : ℕ
  pos : Bool
  deriving DecidableEq

/-- A 3-CNF formula on variables `0, ..., numVars - 1`. -/
structure ThreeCNF where
  numVars : ℕ
  clauses : List (Literal × Literal × Literal)
  wellFormed : ∀ c ∈ clauses,
    c.1.var < numVars ∧ c.2.1.var < numVars ∧ c.2.2.var < numVars

/-- Truth value of a literal under a truth assignment `σ`. -/
def evalLit (σ : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Truth value of a 3-literal clause under a truth assignment `σ`. -/
def evalClause (σ : ℕ → Bool) (c : Literal × Literal × Literal) : Bool :=
  evalLit σ c.1 || evalLit σ c.2.1 || evalLit σ c.2.2

/-- A 3-CNF formula is satisfiable if some truth assignment satisfies every clause. -/
def Satisfiable (φ : ThreeCNF) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ.clauses, evalClause σ c = true

/-- A `k × k` binary matrix is triangular (four variants: ones on the main diagonal with zeros
below or above, or ones on the anti-diagonal with zeros on either side). Adapted from
`mo-261128-c2`. -/
def triangular {k : ℕ} (B : Fin k → Fin k → Fin 2) : Prop :=
  ((∀ i, B i i = 1) ∧
    ((∀ i j, j < i → B i j = 0) ∨ (∀ i j, i < j → B i j = 0))) ∨
  ((∀ i, B i i.rev = 1) ∧
    ((∀ i j, j < i.rev → B i j = 0) ∨ (∀ i j, i.rev < j → B i j = 0)))

/-- Matrix `A` contains a `k × k` triangular submatrix obtained by selecting `k` distinct rows
and `k` distinct columns in arbitrary order. -/
def HasTriangularOfSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (k : ℕ) : Prop :=
  ∃ (r : Fin k → Fin m) (c : Fin k → Fin n),
    Function.Injective r ∧ Function.Injective c ∧
    triangular (fun i j => A (r i) (c j))

/-- A decision instance for the largest triangular submatrix problem: an `m × n` binary matrix `A`
and a threshold `k ≤ min m n`. -/
structure TriInstance where
  m : ℕ
  n : ℕ
  k : ℕ
  hk : k ≤ min m n
  A : Matrix (Fin m) (Fin n) (Fin 2)

/-- The matrix `I.A` has a triangular submatrix of order at least `I.k`. -/
def HasTriangularAtLeast (I : TriInstance) : Prop :=
  ∃ k' : ℕ, I.k ≤ k' ∧ HasTriangularOfSize I.A k'

/-- Self-delimiting binary encoding of a bitstring: each bit `b` is prefixed by `true`, terminated
by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: rest => true :: b :: delimit rest

/-- Self-delimiting binary encoding of a natural number via `Nat.bits`. -/
def encodeNat (n : ℕ) : List Bool :=
  delimit (Nat.bits n)

/-- Binary encoding of a literal: polarity bit followed by binary variable index. -/
def encodeLiteral (l : Literal) : List Bool :=
  l.pos :: encodeNat l.var

/-- Standard binary encoding of a 3-CNF formula. -/
def encodeThreeCNF (φ : ThreeCNF) : List Bool :=
  encodeNat φ.numVars ++
    φ.clauses.flatMap fun c =>
      encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2

/-- Self-delimiting unary encoding of a natural number: `n` copies of `true` terminated by
`false`. -/
def unary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Row-major bitstring of an `m × n` binary matrix. -/
def matrixBits (m n : ℕ) (A : Matrix (Fin m) (Fin n) (Fin 2)) : List Bool :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).map fun j => decide (A i j = 1)

/-- Explicit bit encoding of a `TriInstance`: unary `m`, `n`, `k` followed by the `m × n` matrix
entries in row-major order. -/
def encodeTriInstance (I : TriInstance) : List Bool :=
  unary I.m ++ unary I.n ++ unary I.k ++ matrixBits I.m I.n I.A

/-- Polynomial-time computability by a deterministic multi-stack Turing machine with finite
alphabets on all stacks. -/
def PolyTime {α β : Type} (encodeIn : α → List Bool) (encodeOut : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime encodeIn encodeOut f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- 3-SAT reduces in deterministic polynomial time to deciding whether a binary matrix contains
a triangular submatrix of order at least `k`. -/
theorem main :
    ∃ reduce : ThreeCNF → TriInstance,
      PolyTime encodeThreeCNF encodeTriInstance reduce ∧
      ∀ φ : ThreeCNF, Satisfiable φ ↔ HasTriangularAtLeast (reduce φ) := by
  sorry

end OMA.S_mo_261128_c3
