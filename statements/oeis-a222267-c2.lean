-- corrects: oeis-a222267
import Mathlib

/-!
# A222267: the number of lines of the n X n X n grid, asymptotically 7/(16 zeta(3)) n^6

Source: https://oeis.org/A222267
Credit: completing edition by @pankajarm (former edition: its merged proof credits @nijv; its statement
names no author).

**The entry.** A222267 (offset 2; Clive Tooth): The number of distinct lines defined by an n X n X n
grid of points. Comment: given a cubic n X n X n grid of points, a(n) is the number of distinct
lines produced by constructing a line through every pair of points. Data 28, 253, 1492, 5485,
17092, 41905, ... Jon E. Schoenfield's comment counts each line once by a pair of grid points
(lower index j = x + n*y + n^2*z first, no grid point strictly between them, none beyond the first
end). Clive Tooth conjectured a(n) is about 0.3639537*n^6 (2016); Akiva Weinberger's comment
(Nov 2026) gives the exact constant, a(n) ~ 7/(16*zeta(3))*n^6.

**What is stated.** The grid is the set of the n^3 points `(x, y, z)` with integer coordinates in
`[0, n-1]`, each seen as the point `toR P` of real three-space `Fin 3 → ℝ`. A line defined by the
grid is a real affine line `line[ℝ, toR P, toR Q]` (Mathlib's affine span of two points) through
two distinct grid points `P ≠ Q`. `a n` is the number of distinct such lines (as affine subspaces),
so a line through many grid points is counted once.
Empty case: for n = 0 and n = 1 the grid has fewer than two points, so there is no line and
a(0) = a(1) = 0, the former edition's values (the entry starts at n = 2).
The theorem is the former edition's main, word for word, about this count: a(n)/n^6 tends to
7/(16 zeta(3)).

**Scope.** The clause of the source that the former edition leaves out is the entry's name, the
lines. That edition defines a(n) as the number of Schoenfield pairs (a Finset of pairs of grid
points with `idx`, `primitive` and `beyond`) and proves the limit for that number; its header
follows Schoenfield's comment in words, but no Lean statement or proof says that the pairs count
the lines. This edition defines the lines of the name and proves the limit for their number.
New here is only that the pairs count the lines, in Lean; the limit for the pairs is the former
edition's.

**Earlier edition.** statements/oeis-a222267.lean on upstream main and its merged proof
proofs/oeis-a222267.lean (credited there to @nijv), which proves the limit for the Schoenfield
pairs. This edition keeps that main word for word and reuses that proof, with credit, for the pairs.

**Earlier work.** The limit is Akiva Weinberger's argument in the entry (Nov 2026), after Clive
Tooth's numerical conjecture (2016); the pair characterization is Jon E. Schoenfield's comment
(2013). No earlier Lean proof that the pairs count the lines was found: no oeis-a222267-c2
statement, receipt or pull request (the project's list of taken editions), no chalu72 corrected
branch, no PythonProgrammer77 research note, none in the project's lane branches or pad; none
found.
-/

namespace OMA.S_oeis_a222267_c2
open Filter Topology Finset

/-- A point of the n × n × n grid, as `(x, y, z)`. -/
abbrev Point := ℕ × ℕ × ℕ

/-- The grid of n^3 points with coordinates in `[0, n - 1]^3`. -/
def grid (n : ℕ) : Finset Point :=
  Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)

/-- A grid point as a point of real three-space. -/
def toR (P : Point) : Fin 3 → ℝ := ![(P.1 : ℝ), (P.2.1 : ℝ), (P.2.2 : ℝ)]

/-- `L` is a line defined by the grid: the real line through two distinct grid points. -/
def IsGridLine (n : ℕ) (L : AffineSubspace ℝ (Fin 3 → ℝ)) : Prop :=
  ∃ P ∈ grid n, ∃ Q ∈ grid n, P ≠ Q ∧ L = line[ℝ, toR P, toR Q]

/-- A222267(n): the number of distinct lines defined by the n × n × n grid. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {L : AffineSubspace ℝ (Fin 3 → ℝ) // IsGridLine n L}

/-- The former edition's main, word for word, for the number of lines. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 6) Filter.atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
  sorry

end OMA.S_oeis_a222267_c2
