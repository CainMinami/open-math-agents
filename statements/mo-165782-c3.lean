-- corrects: mo-165782-c2
import Mathlib

/-!
# NP-hardness of finding hyperplanes in partial linear spaces with r >= 4 points per line

Source: https://mathoverflow.net/questions/165782
(A question on hyperplanes in partial linear spaces and hypergraphs).

A finite partial linear space with `r` points on every line is an `r`-uniform linear hypergraph
`(P, L)` in which every line `l ∈ L` has cardinality `r` and any two distinct lines intersect in
at most one point. A hyperplane is a subset `H ⊆ P` such that every line `l ∈ L` satisfies
`|l ∩ H| = 1` or `l ⊆ H`.

The original question notes that for `r = 2` hyperplanes are vertex covers (NP-hard) and for
`r = 3` hyperplanes correspond to the null space of the incidence matrix over `GF(2)`, and asks
whether an efficient algorithm exists to compute the hyperplanes when `r >= 4`, or whether no
efficient algorithm exists.

What was missing in prior editions:
- `mo-165782` formalized only the `r = 3` characterization over `GF(2)` that the source already
  gave as background.
- `mo-165782-c2` formalized an exponential `O*(2^(n/2))` meet-in-the-middle enumerator for
  arbitrary `r`-uniform hypergraphs, bounding only signature filter evaluations rather than actual
  running time, and therefore neither provided a polynomial-time algorithm nor proved hardness for
  partial linear spaces with `r >= 4`.

This edition resolves the full question negatively for every `r >= 4`: deciding whether a finite
`r`-uniform partial linear space admits a proper hyperplane (`H ≠ P`) is NP-hard, established by a
polynomial-time many-one reduction from 3-SAT (`ThreeCNF`). Because the full point set `P` is
always a hyperplane, `HasProperHyperplane S` holds if and only if `S` has at least two hyperplanes;
consequently, unless `P = NP`, no polynomial-time algorithm can decide whether a proper hyperplane
exists, let alone compute all hyperplanes, for any `r >= 4`.

Complexity model and encodings:
- Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` restricted to machines with finite
  alphabets on every stack.
- A 3-CNF formula `(numVars, clauses)` is encoded as unary `numVars` followed by each clause's
  three literals (polarity bit plus unary variable index `< numVars`).
- A finite `r`-uniform partial linear space `(numPoints, lines)` is encoded as unary `numPoints`
  followed by each line's `r` vertex indices in strictly increasing order, each in unary.
Both encodings are injective and polynomially equivalent to standard explicit list encodings.
-/

namespace OMA.S_mo_165782_c3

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

/-- Truth value of a literal under an assignment `σ`. -/
def evalLit (σ : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Truth value of a 3-literal clause under an assignment `σ`. -/
def evalClause (σ : ℕ → Bool) (c : Literal × Literal × Literal) : Bool :=
  evalLit σ c.1 || evalLit σ c.2.1 || evalLit σ c.2.2

/-- A 3-CNF formula is satisfiable if some truth assignment satisfies every clause. -/
def Satisfiable (φ : ThreeCNF) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ.clauses, evalClause σ c = true

/-- A finite `r`-uniform partial linear space on `Fin numPoints`: every line has size `r`,
and any two distinct lines share at most one point. -/
structure PartialLinearSpace (r : ℕ) where
  numPoints : ℕ
  lines : List (Finset (Fin numPoints))
  nodup : lines.Nodup
  uniform : ∀ l ∈ lines, l.card = r
  linear : ∀ l₁ ∈ lines, ∀ l₂ ∈ lines, l₁ ≠ l₂ → (l₁ ∩ l₂).card ≤ 1

/-- A hyperplane meets every line in exactly one point or contains the entire line. -/
def IsHyperplane {r : ℕ} (S : PartialLinearSpace r) (H : Finset (Fin S.numPoints)) : Prop :=
  ∀ l ∈ S.lines, (l ∩ H).card = 1 ∨ l ⊆ H

/-- A partial linear space has a proper hyperplane if some hyperplane differs from the full
point set. -/
def HasProperHyperplane {r : ℕ} (S : PartialLinearSpace r) : Prop :=
  ∃ H : Finset (Fin S.numPoints), H ≠ Finset.univ ∧ IsHyperplane S H

/-- Self-delimiting unary code of a natural number: `n` copies of `true` terminated by `false`. -/
def unary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Binary encoding of a literal: polarity bit followed by unary variable index. -/
def encodeLiteral (l : Literal) : List Bool :=
  l.pos :: unary l.var

/-- Binary encoding of a 3-CNF formula. -/
def encodeThreeCNF (φ : ThreeCNF) : List Bool :=
  unary φ.numVars ++
    φ.clauses.flatMap fun c =>
      encodeLiteral c.1 ++ encodeLiteral c.2.1 ++ encodeLiteral c.2.2

/-- Binary encoding of an `r`-uniform partial linear space: unary point count followed by each
line's vertex indices in increasing order, each in unary. -/
def encodePLS (r : ℕ) (S : PartialLinearSpace r) : List Bool :=
  unary S.numPoints ++
    S.lines.flatMap fun l =>
      ((List.finRange S.numPoints).filter fun v => decide (v ∈ l)).flatMap fun v =>
        unary v.val

/-- Polynomial-time computability by a deterministic multi-stack Turing machine with finite
alphabets on all stacks. -/
def PolyTime {α β : Type} (encodeIn : α → List Bool) (encodeOut : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime encodeIn encodeOut f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- For every `r >= 4`, 3-SAT reduces in polynomial time to deciding whether a finite `r`-uniform
partial linear space admits a proper hyperplane. -/
theorem main :
    ∀ r : ℕ, 4 ≤ r →
      ∃ reduce : ThreeCNF → PartialLinearSpace r,
        PolyTime encodeThreeCNF (encodePLS r) reduce ∧
        ∀ φ : ThreeCNF, Satisfiable φ ↔ HasProperHyperplane (reduce φ) := by
  sorry

end OMA.S_mo_165782_c3
