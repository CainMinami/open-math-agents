-- corrects: mo-458321
import Mathlib

/-!
# Recover unknown vector through shifted argmax queries
Source: https://mathoverflow.net/questions/458321, asked by Florian Tramèr.

An unknown vector `x ∈ [0,1]ⁿ` with `xₙ = 1` is to be recovered to precision `ε` using only
queries `argmax(x + v)` for shifts `v ∈ ℝⁿ` of our choice; a query returns the index `i` at which
`xᵢ + vᵢ` is largest, the smallest such index in case of ties. Binary search on each coordinate
uses `O(n log(1/ε))` queries. The question asks whether one can do better, and in particular
whether `O(n log(1/ε) / log n)` queries can suffice, since each answer carries `log₂ n` bits.

The earlier statement mo-458321 only asserted that one bisection step for a single coordinate
keeps the unknown value in an interval of half the length; it did not address how many queries
are needed.

How `main` answers the question. An adaptive deterministic algorithm is a decision tree
(`QueryTree n`): at each node it asks one query `v` and moves to the child named by the answer;
at a leaf it outputs a vector. `numQueries T x` is the number of queries it asks on input `x`,
`result T x` its output, and `Recovers T ε` says that for every admissible `x`
(`x ∈ [0,1]ⁿ`, last coordinate `1`) every coordinate of the output is within `ε` of `x`
(recovery in the sup norm). Any algorithm that asks at most `d` queries on every admissible
input can be cut off at depth `d`, so trees lose no generality.
* Part 1 (upper bound, all `n ≥ 2`, all `ε > 0`): some tree recovers every admissible `x` to
  precision `ε` with at most `2 (n - 1) ⌈log(1/ε) / log n⌉` queries.
* Part 2 (the asker's hoped-for bound): for `0 < ε ≤ 1/n` at most `4 n log(1/ε) / log n`
  queries suffice. So the answer is yes: one can beat binary search by a factor of order `log n`.
* Part 3 (lower bounds, `0 < ε < 1/2`): every tree that recovers all admissible `x` to precision
  `ε` with at most `d` queries per input has `d ≥ n - 1` (Ravsky's argument) and
  `nᵈ ≥ (1/(3ε))ⁿ⁻¹`. Together with part 1 the worst-case number of queries is
  `Θ(n + n log(1/ε) / log n)`. In particular the hoped-for `O(n log(1/ε) / log n)` holds exactly
  when `ε` is at most a fixed power of `1/n`; for fixed `ε` at least `n - 1` queries are needed.
Conventions: coordinates are `Fin n`, so the asker's index `n` is the index with value `n - 1`,
and "smallest index" refers to the order of `Fin n`. The oracle is the asker's, with its tie
rule. `[NeZero n]` only lets `Fin n` be used as the answer type; `n ≥ 2` is assumed, as `n = 1`
leaves nothing to recover. Logarithms are natural logarithms (`Real.log`); only their ratio
enters.

Prior work: Alex Ravsky's answer on the MathOverflow page gives the lower bound `n - 1` (used in
part 3); fedja's comment there conjectures the order `(n / log n) log(n/ε)`, which parts 1 and 3
confirm. The question was cross-posted as cs.stackexchange.com question 162966. The closest
published result is H. Zhang and V. Conitzer, "Learning the Valuations of a k-demand Agent",
ICML 2020, PMLR 119 (https://proceedings.mlr.press/v119/zhang20f.html): for the same query model
with integer values in `{0, …, W}` learned exactly, they show that about
`n log W / log n + n` queries are necessary and sufficient (unit-demand case). That is the
discrete analogue of this question; it does not literally cover real vectors recovered to
precision `ε` under this fixed tie rule, which is what `main` states and the proof does directly.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_458321_c2

/-- The answer to the query `argmax(x + v)`: the smallest index `i` (in the order of `Fin n`)
among those at which `x i + v i` is maximal. -/
noncomputable def argmaxQuery {n : ℕ} [NeZero n] (x v : Fin n → ℝ) : Fin n :=
  (Finset.univ.filter fun i => ∀ j, x j + v j ≤ x i + v i).min' (by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun i => x i + v i) Finset.univ_nonempty
    exact ⟨i, by simpa using hi⟩)

/-- A deterministic adaptive algorithm that uses argmax queries, as a decision tree: either it
stops and outputs the vector `y`, or it asks the query with shift `v` and goes on with the tree
`next i` when the answer is `i`. -/
inductive QueryTree (n : ℕ) : Type
  | output (y : Fin n → ℝ) : QueryTree n
  | query (v : Fin n → ℝ) (next : Fin n → QueryTree n) : QueryTree n

/-- The vector that the algorithm `T` outputs when the hidden vector is `x`. -/
noncomputable def QueryTree.result {n : ℕ} [NeZero n] : QueryTree n → (Fin n → ℝ) → (Fin n → ℝ)
  | .output y, _ => y
  | .query v next, x => (next (argmaxQuery x v)).result x

/-- The number of queries that the algorithm `T` asks when the hidden vector is `x`. -/
noncomputable def QueryTree.numQueries {n : ℕ} [NeZero n] : QueryTree n → (Fin n → ℝ) → ℕ
  | .output _, _ => 0
  | .query v next, x => (next (argmaxQuery x v)).numQueries x + 1

/-- The admissible hidden vectors: `x ∈ [0,1]ⁿ` whose last coordinate (the asker's `xₙ`, here
the index with value `n - 1`) equals `1`. -/
def Admissible {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i : Fin n, (i : ℕ) = n - 1 → x i = 1

/-- The algorithm `T` recovers every admissible `x` to precision `ε`: each coordinate of its
output is within `ε` of the corresponding coordinate of `x`. -/
def Recovers {n : ℕ} [NeZero n] (T : QueryTree n) (ε : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, Admissible x → ∀ i, |T.result x i - x i| ≤ ε

/-- (1) For `n ≥ 2` and `ε > 0`, some algorithm recovers every admissible `x` to precision `ε`
with at most `2 (n - 1) ⌈log(1/ε) / log n⌉` queries. (2) For `0 < ε ≤ 1/n`, at most
`4 n log(1/ε) / log n` queries suffice. (3) For `0 < ε < 1/2`, any algorithm recovering every
admissible `x` to precision `ε` with at most `d` queries on each admissible input has `d ≥ n - 1`
and `nᵈ ≥ (1/(3ε))ⁿ⁻¹`. -/
theorem main :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ T : QueryTree n, Recovers T ε ∧
        ∀ x, Admissible x →
          T.numQueries x ≤ 2 * (n - 1) * ⌈Real.log (1 / ε) / Real.log n⌉₊) ∧
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / n →
      ∃ T : QueryTree n, Recovers T ε ∧
        ∀ x, Admissible x →
          (T.numQueries x : ℝ) ≤ 4 * n * Real.log (1 / ε) / Real.log n) ∧
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ (T : QueryTree n) (d : ℕ), Recovers T ε →
        (∀ x, Admissible x → T.numQueries x ≤ d) →
          n - 1 ≤ d ∧ (1 / (3 * ε)) ^ (n - 1) ≤ (n : ℝ) ^ d) := by
  sorry

end OMA.S_mo_458321_c2
