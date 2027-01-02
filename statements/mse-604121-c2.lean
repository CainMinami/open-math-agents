-- corrects: mse-604121
import Mathlib

/-!
q sin q is small, https://math.stackexchange.com/questions/604121/q-sin-q-is-small
Credit: @Harry-Jing

What the source asks. It is unknown whether for every `c > 0` there are infinitely many integers
`n` with `|n sin n| < c`. Let `ℚ_m` be the set of rationals whose denominator in lowest terms is at
most `m`. What can we say about the weakened problem: for every `c > 0` there are an `m` and
infinitely many `q ∈ ℚ_m` with `|q sin q| < c`? Has this been solved for some fixed `m`?

What this edition states, in three parts. Part 1 answers the weakened problem as posed. Parts 2 and 3
are a partial answer to the last sentence: a reduction to the open problem, not a solution of it.
1. The weakened problem, where `m` may depend on `c`, has a positive answer, and every
   `m > π / c` works.
2. For a fixed `m` (the last sentence of the question) nothing is gained by allowing denominators:
   for every `m ≥ 1`, the statement that for every `c > 0` infinitely many `q ∈ ℚ_m` satisfy
   `|q sin q| < c` is equivalent to the original statement about integers.
3. The original statement about integers is equivalent to: for every `ε > 0` there are infinitely
   many rationals `r` with `|π - r| < ε / (denominator of r)^2`, that is, `π` is not badly
   approximable.

NOT covered: whether the equivalent statements in 2 and 3 are true. That is the open problem quoted
in the question, and this edition does not settle it; it shows that the version with a fixed `m`
is the same open problem for every `m`.

Whose result: the thread has no answer. The argument is our own and elementary (Dirichlet
approximation of `m π`, and `|sin (d x)| ≤ d |sin x|` for a natural number `d`).

What the earlier statement got wrong: it stated only that some `m` depending on `c` exists, which
follows at once from Dirichlet's theorem, and left out the version with a fixed `m`.

Conventions: `q.den` is the positive denominator of `q : ℚ` in lowest terms, `sin` is `Real.sin`
(radians), `n` ranges over all integers, and infinitely many means that the set is infinite.
-/

namespace OMA.S_mse_604121_c2

/-- `ℚ_m`: the rationals whose denominator in lowest terms is at most `m`. -/
def RatDenLE (m : ℕ) : Set ℚ := {q : ℚ | q.den ≤ m}

/-- The original statement: for every `c > 0` infinitely many integers `n` have `|n sin n| < c`. -/
def IntegerProblem : Prop :=
  ∀ c : ℝ, 0 < c → {n : ℤ | |(n : ℝ) * Real.sin (n : ℝ)| < c}.Infinite

/-- The weakened statement for one fixed `m`: for every `c > 0` infinitely many `q ∈ ℚ_m` have
`|q sin q| < c`. -/
def FixedDenominatorProblem (m : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → {q : ℚ | q ∈ RatDenLE m ∧ |(q : ℝ) * Real.sin (q : ℝ)| < c}.Infinite

theorem main :
    (∀ c : ℝ, 0 < c → ∀ m : ℕ, Real.pi / c < m →
      {q : ℚ | q ∈ RatDenLE m ∧ |(q : ℝ) * Real.sin (q : ℝ)| < c}.Infinite) ∧
    (∀ m : ℕ, 1 ≤ m → (FixedDenominatorProblem m ↔ IntegerProblem)) ∧
    (IntegerProblem ↔
      ∀ ε : ℝ, 0 < ε → {r : ℚ | |Real.pi - (r : ℝ)| < ε / (r.den : ℝ) ^ 2}.Infinite) := by sorry

end OMA.S_mse_604121_c2
