-- corrects: arxiv-2307.06733
import Mathlib

/-!
# Worst-case optimal value sensitivity in linear programming (arXiv:2307.06733)

Source: `https://arxiv.org/abs/2307.06733` (Milan Hladík, *Linear programming sensitivity measured
by the optimal value worst-case analysis*).

The parent statement `statements/arxiv-2307.06733.lean` (PR `#143194`, no `Credit:` line) stated
only equation `(8)` of Section 2.4 (`R_A = 0`, `R_b = 0`, `R_c = c ≥ 0`). The open review flag
(`2026-12-13`, PR `#145194`) notes that this is a routine special case and does not cover the
paper's main sensitivity theory.

What is stated here (`main`, all conjuncts):
- (0) The parent statement verbatim (Section 2.4, equation `(8)`).
- (1) Equation `(2)` (`thmOvrTypaOnumf`): for nonnegative radii and every `α ≥ 0` such that all
  realizations in the `α`-box are primal and dual feasible, `boxWorst` is attained at one of the
  `2^m` sign-vector realizations `(A - α diag(s) R_A, b + α diag(s) R_b, c + α R_c)`.
- (2) `lmmRohn`, `lmmRohnWorst`, and `propNondeg`: at a unique nondegenerate optimal basis `(B, x*,
  y*)`, `optimalValue A' b' c'` agrees with the first-order expansion up to `O(α^2)` uniformly on
  the `α`-box, `boxWorst` equals `cᵀ x* + α * dwVal x* y* R_A R_b R_c + O(α^2)`, and the right
  derivative at `0` equals `dwVal x* y* R_A R_b R_c`.
- (3) `lmmRohnAdap`: for any (possibly degenerate) optimal basis `(B, x*, y*)`, the same `O(α^2)`
  expansion holds uniformly over realizations in the `α`-box for which `B` remains an optimal basis.
- (4) `propDwUpperBound`: under the paper's regularity hypotheses (linearly independent rows of `A`,
  strictly positive primal feasible `x⁰`, strictly dual feasible `y⁰`), `boxWorst` is finite near
  `0`, and the upper right-hand quotient `limsup` at `0⁺` is at most `max_{B ∈ ℬ} dwVal(B)`.
- (5) Refutation of `propDwAttain` (Section 2.1, repeated in Section 4 Conclusion): for the explicit
  all-integer `3 × 5` regular LP `(ceA, ceB, ceC)` with nonnegative radii `(ceRA, ceRb, ceRc)`,
  the right derivative `d_w` exists and equals `37 / 2`, whereas `dwVal x y ≠ 37 / 2` for every
  optimal basis `B` of `(ceA, ceB, ceC)` (in fact `dwVal x₁ y₂ ≠ 37 / 2` for every pair of optimal
  bases `B₁, B₂`, since all basic values are integers); the value `37 / 2` is attained by the
  non-basic optimal pair `x* = (1/2, 1/2, 0, 0, 0)`, `y* = (1, 13/2, -3/2)` coming from the
  column triple `(0, 1, 4)` that is singular at `α = 0` but optimal for all small `α > 0`.
- (6) Normalized derivative `d_r`, scaling invariance (Section 2.4 Proposition), and unit-perturbation
  special cases (Section 2.4 Corollary `(1)`–`(3)`).
- (7) Algebraic reduction of Section 2.2 (`propDwNP`, `A = [M | -M]`, `b = 0`, `c = e`, `R_A = 0`,
  `R_b = e`, `R_c = 0`) and the LP characterization of `max_{B ∈ ℬ} d_w(B)` when `R_A = 0, R_b = 0`
  (Section 2.2 Remark).
- (8) Inequality-form worst-case identity (Section 2.5, `lpTypC`) and the corrected special case
  `R_A = 0, R_c = 0, R_b = b ≥ 0`, giving right derivative `-f(A, b, c)` (not `+f(A, b, c)`).

Discrepancies noted in `arXiv:2307.06733` (`drce_lp_arxiv.tex`):
- Proposition `propDwAttain` (lines 416–421, repeated in Conclusion line 942) is false under the
  stated regularity hypotheses: its argument fixes `B ∈ ℬ` (optimal bases of the unperturbed LP,
  where `A_B` is nonsingular by line 203), overlooking column triples that are singular at `α = 0`
  and become optimal bases for small `α > 0`. The `3 × 5` instance `(ceA, ..., ceRc)` refutes it.
- The argument for `propDwUpperBound` (line 392) similarly claims every small perturbation shares
  an optimal basis `B ∈ ℬ` with the unperturbed LP, which the same `3 × 5` instance refutes; the
  inequality `propDwUpperBound` itself still holds (via the primal-dual identity and convexity).
- Section 2.5 line 693 claims `d_w = f(A, b, c)` for `min cᵀ x` subject to `A x ≤ b, x ≥ 0` with
  `R_A = 0, R_c = 0, R_b = b ≥ 0`; since `b - α b = (1 - α) b`, the value is `(1 - α) f(A, b, c)`
  and the right derivative is `-f(A, b, c)` (which is `≥ 0` because `x = 0` is feasible so `f ≤ 0`).
- Section 2.5 lines 707 and 710 cite form `(lpTypC)` instead of `(lpTypB)` and write `max` instead
  of `min`.
- Section 2.2 `propDwNP` (lines 473 and 482) writes `-e ≤ M y ≤ e` where the dual of `[M | -M] x = 0`
  gives `-e ≤ Mᵀ y ≤ e` (equal when `M` is symmetric).

Conventions mapped to Mathlib: `feasible`, `optimalValue`, and `worstValue` match the parent
statement verbatim. `IsOptBasis` requires a cardinality-`m` column set `B` with linearly independent
columns, primal feasibility with support in `B`, dual feasibility, and zero reduced cost on `B`.
`IsRegular` encodes linear independence of the rows of `A`, a strictly positive primal feasible
point, and a strictly dual feasible point.

Credit: @yhay81.

Not covered:
- Computational complexity (NP-hardness) assertions in Section 2.2 (`propDwNP` and the following
  proposition) and Section 2.3's infinitesimal-simplex pivoting algorithm.
- The general open question on whether `d_w = d_w(B)` is checkable in polynomial time, and the
  polynomial-time question for inequality-form LP in Section 2.5.
- Numerical examples and Netlib benchmark tables in Section 3.
-/

namespace OMA.S_arxiv_2307_06733_c2

/-- Primal feasible region `{x ≥ 0 | A x = b}` (parent definition verbatim). -/
def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A.mulVec x = b ∧ ∀ i, 0 ≤ x i}

/-- Optimal value `inf {cᵀ x | x ∈ feasible A b}` in `EReal` (parent definition verbatim). -/
noncomputable def optimalValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) : EReal :=
  sInf ((fun x => ((dotProduct c x : ℝ) : EReal)) '' feasible A b)

/-- Worst-case optimal value for proportional objective perturbation (parent definition verbatim). -/
noncomputable def worstValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α : ℝ) : EReal :=
  sSup (optimalValue A b '' {d | ∀ i, c i - α * c i ≤ d i ∧ d i ≤ c i + α * c i})

/-- Dual feasible region `{y | Aᵀ y ≤ c}`. -/
def dualFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    Set (Fin m → ℝ) :=
  {y | ∀ j, dotProduct (fun i => A i j) y ≤ c j}

/-- Membership in the `α`-interval box around `(A, b, c)` with radii `(RA, Rb, Rc)`. -/
def InBox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (α : ℝ)
    (A' : Matrix (Fin m) (Fin n) ℝ) (b' : Fin m → ℝ) (c' : Fin n → ℝ) : Prop :=
  (∀ i j, A i j - α * RA i j ≤ A' i j ∧ A' i j ≤ A i j + α * RA i j) ∧
  (∀ i, b i - α * Rb i ≤ b' i ∧ b' i ≤ b i + α * Rb i) ∧
  (∀ j, c j - α * Rc j ≤ c' j ∧ c' j ≤ c j + α * Rc j)

/-- Worst-case optimal value over the `α`-interval box around `(A, b, c)`. -/
noncomputable def boxWorst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
    (α : ℝ) : EReal :=
  sSup {v : EReal | ∃ A' b' c', InBox A b c RA Rb Rc α A' b' c' ∧ v = optimalValue A' b' c'}

/-- Sign vector in `{±1}^m` encoded by `Fin m → Bool`. -/
def signVec {m : ℕ} (s : Fin m → Bool) : Fin m → ℝ :=
  fun i => if s i then 1 else -1

/-- Sign-vector vertex matrix `A - α diag(s) RA`. -/
def pertA {m n : ℕ} (A RA : Matrix (Fin m) (Fin n) ℝ) (s : Fin m → Bool) (α : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => A i j - α * signVec s i * RA i j

/-- Sign-vector vertex vector `b + α diag(s) Rb`. -/
def pertB {m : ℕ} (b Rb : Fin m → ℝ) (s : Fin m → Bool) (α : ℝ) : Fin m → ℝ :=
  fun i => b i + α * signVec s i * Rb i

/-- Worst-case objective vertex `c + α Rc`. -/
def pertC {n : ℕ} (c Rc : Fin n → ℝ) (α : ℝ) : Fin n → ℝ :=
  fun j => c j + α * Rc j

/-- Sensitivity formula `|y|ᵀ RA x + |y|ᵀ Rb + xᵀ Rc`. -/
def dwVal {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ)
    (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, |y i| * RA i j * x j) + (∑ i, |y i| * Rb i) + (∑ j, x j * Rc j)

/-- First-order variation `yᵀ (A - A') x + yᵀ (b' - b) + xᵀ (c' - c)`. -/
def firstOrder {m n : ℕ} (A A' : Matrix (Fin m) (Fin n) ℝ) (b b' : Fin m → ℝ)
    (c c' : Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  dotProduct y ((A - A').mulVec x) + dotProduct y (b' - b) + dotProduct x (c' - c)

/-- Optimal basis `B` of cardinality `m` with primal vector `x` and dual vector `y`. -/
def IsOptBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  B.card = m ∧
  LinearIndependent ℝ (fun j : B => fun i : Fin m => A i j.1) ∧
  x ∈ feasible A b ∧ (∀ j, j ∉ B → x j = 0) ∧
  y ∈ dualFeasible A c ∧ (∀ j, j ∈ B → dotProduct (fun i => A i j) y = c j)

/-- Nondegenerate optimal basis: strictly positive basic variables and reduced costs. -/
def IsNondegOptBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  IsOptBasis A b c B x y ∧
  (∀ j, j ∈ B → 0 < x j) ∧
  (∀ j, j ∉ B → dotProduct (fun i => A i j) y < c j)

/-- Regularity hypotheses from Section 2.1 (lines 370–376). -/
def IsRegular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  (∀ y : Fin m → ℝ, A.vecMul y = 0 → y = 0) ∧
  (∃ x0 : Fin n → ℝ, A.mulVec x0 = b ∧ ∀ j, 0 < x0 j) ∧
  (∃ y0 : Fin m → ℝ, ∀ j, dotProduct (fun i => A i j) y0 < c j)

/-- Frobenius norm `‖(RA, Rb, Rc)‖_F`. -/
noncomputable def frobNorm {m n : ℕ} (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ)
    (Rc : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, RA i j ^ 2) + (∑ i, Rb i ^ 2) + (∑ j, Rc j ^ 2))

/-- Normalized worst-case directional derivative `d_r` from Section 2.4. -/
noncomputable def normWorstDeriv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) : ℝ :=
  let τ := (frobNorm RA Rb Rc)⁻¹
  sSup {r : ℝ | ∃ A' b' c', InBox A b c RA Rb Rc τ A' b' c' ∧
    HasDerivWithinAt
      (fun α : ℝ => (optimalValue (A + α • (A' - A)) (b + α • (b' - b)) (c + α • (c' - c))).toReal)
      r (Set.Ici 0) 0}

/-- Nonnegative radii predicate. -/
def NonnegRadii {m n : ℕ} (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ)
    (Rc : Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ RA i j) ∧ (∀ i, 0 ≤ Rb i) ∧ (∀ j, 0 ≤ Rc j)

/-- Block matrix `[M | -M]` used in Section 2.2 (`propDwNP`). -/
def blockPosNeg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin (m + m)) ℝ :=
  fun i j => match finSumFinEquiv.symm j with
    | Sum.inl k => M i k
    | Sum.inr k => -M i k

/-- Feasible set `{x ≥ 0 | A x ≤ b}` for inequality-form LP `(lpTypC)`. -/
def ineqFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ i, A.mulVec x i ≤ b i) ∧ ∀ j, 0 ≤ x j}

/-- Optimal value for inequality-form LP `(lpTypC)`. -/
noncomputable def ineqOptVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) : EReal :=
  sInf ((fun x => ((dotProduct c x : ℝ) : EReal)) '' ineqFeasible A b)

/-- Worst-case optimal value for inequality-form LP `(lpTypC)`. -/
noncomputable def ineqWorst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
    (α : ℝ) : EReal :=
  sSup {v : EReal | ∃ A' b' c', InBox A b c RA Rb Rc α A' b' c' ∧ v = ineqOptVal A' b' c'}

/-- Matrix `A` of the explicit `3 × 5` regular counterexample to `propDwAttain`. -/
def ceA : Matrix (Fin 3) (Fin 5) ℝ :=
  !![1, 1, 1, 2, -5; 0, 0, -1, 0, 1; 0, 0, 0, 1, -1]

/-- Right-hand side `b` of the counterexample to `propDwAttain`. -/
def ceB : Fin 3 → ℝ := ![1, 0, 0]

/-- Cost vector `c` of the counterexample to `propDwAttain`. -/
def ceC : Fin 5 → ℝ := ![1, 1, 3, 1, 3]

/-- Matrix radius `R_A ≥ 0` of the counterexample to `propDwAttain`. -/
def ceRA : Matrix (Fin 3) (Fin 5) ℝ :=
  !![2, 0, 0, 2, 1; 0, 0, 2, 1, 2; 0, 2, 1, 0, 1]

/-- Right-hand side radius `R_b ≥ 0` of the counterexample to `propDwAttain`. -/
def ceRb : Fin 3 → ℝ := ![0, 2, 1]

/-- Cost radius `R_c ≥ 0` of the counterexample to `propDwAttain`. -/
def ceRc : Fin 5 → ℝ := ![2, 1, 0, 2, 0]

/-- Combined formalization of the main results of `arXiv:2307.06733`, including the parent
statement, the corrected sign in Section 2.5, and the refutation of Proposition `propDwAttain`. -/
theorem main :
    -- (0) Parent statement verbatim (Section 2.4, eq. (8))
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
      (c x : Fin n → ℝ), (∀ i, 0 ≤ c i) → x ∈ feasible A b →
      (∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) →
      (∀ α ≥ 0, worstValue A b c α = optimalValue A b ((1 + α) • c) ∧
        worstValue A b c α = (((1 + α) * dotProduct c x : ℝ) : EReal)) ∧
      HasDerivWithinAt (fun α => (worstValue A b c α).toReal) (dotProduct c x)
        (Set.Ici 0) 0) ∧
    -- (1) Sign-vector vertex characterization of boxWorst (eq. (2), thmOvrTypaOnumf)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (α : ℝ),
      NonnegRadii RA Rb Rc → 0 ≤ α →
      (∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (feasible A' b').Nonempty ∧ (dualFeasible A' c').Nonempty) →
      ∃ s : Fin m → Bool,
        boxWorst A b c RA Rb Rc α =
          optimalValue (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α) ∧
        ∀ s' : Fin m → Bool,
          optimalValue (pertA A RA s' α) (pertB b Rb s' α) (pertC c Rc α) ≤
            optimalValue (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α)) ∧
    -- (2) Nondegenerate perturbation theory (lmmRohn, lmmRohnWorst, propNondeg)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      NonnegRadii RA Rb Rc → IsNondegOptBasis A b c B x y →
      (∃ α0 > 0, ∃ K ≥ 0, ∀ α, 0 ≤ α → α ≤ α0 →
        (∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
          (∃ v : ℝ, optimalValue A' b' c' = v) ∧
          |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
            K * α ^ 2) ∧
        (∃ v : ℝ, boxWorst A b c RA Rb Rc α = v) ∧
        |(boxWorst A b c RA Rb Rc α).toReal - (dotProduct c x + α * dwVal x y RA Rb Rc)| ≤
          K * α ^ 2) ∧
      HasDerivWithinAt (fun α => (boxWorst A b c RA Rb Rc α).toReal)
        (dwVal x y RA Rb Rc) (Set.Ici 0) 0) ∧
    -- (3) Adapted perturbation expansion for possibly degenerate optimal basis (lmmRohnAdap)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      NonnegRadii RA Rb Rc → IsOptBasis A b c B x y →
      ∃ α0 > 0, ∃ K ≥ 0, ∀ α, 0 ≤ α → α ≤ α0 →
        ∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
          (∃ x' y', IsOptBasis A' b' c' B x' y') →
          (∃ v : ℝ, optimalValue A' b' c' = v) ∧
          |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
            K * α ^ 2) ∧
    -- (4) Upper bound in the regular degenerate case (propDwUpperBound)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ),
      NonnegRadii RA Rb Rc → IsRegular A b c →
      ∃ (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
        IsOptBasis A b c B x y ∧
        (∀ B' x' y', IsOptBasis A b c B' x' y' →
          dwVal x' y' RA Rb Rc ≤ dwVal x y RA Rb Rc) ∧
        (∃ α0 > 0, ∀ α, 0 ≤ α → α ≤ α0 → ∃ v : ℝ, boxWorst A b c RA Rb Rc α = v) ∧
        (∀ ε > 0, ∃ α0 > 0, ∀ α, 0 < α → α ≤ α0 →
          ((boxWorst A b c RA Rb Rc α).toReal - (optimalValue A b c).toReal) / α ≤
            dwVal x y RA Rb Rc + ε)) ∧
    -- (5) Counterexample refuting Proposition propDwAttain (even across pairs of optimal bases)
    (NonnegRadii ceRA ceRb ceRc ∧
      IsRegular ceA ceB ceC ∧
      optimalValue ceA ceB ceC = ((1 : ℝ) : EReal) ∧
      HasDerivWithinAt (fun α => (boxWorst ceA ceB ceC ceRA ceRb ceRc α).toReal)
        (37 / 2) (Set.Ici 0) 0 ∧
      (∀ B1 x1 y1 B2 x2 y2, IsOptBasis ceA ceB ceC B1 x1 y1 → IsOptBasis ceA ceB ceC B2 x2 y2 →
        dwVal x1 y2 ceRA ceRb ceRc ≠ 37 / 2) ∧
      (∃ x y, x ∈ feasible ceA ceB ∧ y ∈ dualFeasible ceA ceC ∧
        dotProduct ceC x = 1 ∧ dotProduct ceB y = 1 ∧
        dwVal x y ceRA ceRb ceRc = 37 / 2)) ∧
    -- (6) Normalized derivative d_r, scaling invariance, and unit-perturbation corollary (Sec. 2.4)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      NonnegRadii RA Rb Rc → IsNondegOptBasis A b c B x y →
      (0 < frobNorm RA Rb Rc →
        normWorstDeriv A b c RA Rb Rc = dwVal x y RA Rb Rc / frobNorm RA Rb Rc) ∧
      (∀ β γ : ℝ, 0 < β → 0 < γ →
        (∀ α ≥ 0, boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α =
          ((β : ℝ) : EReal) * boxWorst A b c RA Rb Rc (γ * α / β)) ∧
        HasDerivWithinAt
          (fun α => (boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α).toReal)
          (γ * dwVal x y RA Rb Rc) (Set.Ici 0) 0 ∧
        (0 < frobNorm RA Rb Rc →
          normWorstDeriv (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) =
            normWorstDeriv A b c RA Rb Rc))) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      IsNondegOptBasis A b c B x y →
      (∀ j : Fin n,
        dwVal x y 0 0 (Pi.single j 1) = x j ∧
        normWorstDeriv A b c 0 0 (Pi.single j 1) = x j) ∧
      (∀ i : Fin m,
        dwVal x y 0 (Pi.single i 1) 0 = |y i| ∧
        normWorstDeriv A b c 0 (Pi.single i 1) 0 = |y i|) ∧
      (∀ (i : Fin m) (j : Fin n),
        let E : Matrix (Fin m) (Fin n) ℝ := fun r t => if r = i ∧ t = j then 1 else 0
        dwVal x y E 0 0 = |y i * x j| ∧
        normWorstDeriv A b c E 0 0 = |y i * x j|)) ∧
    -- (7) Section 2.2 algebraic reduction (propDwNP) and Remark (R_A = 0, R_b = 0)
    (∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ), IsUnit M.det →
      let A := blockPosNeg M
      let e : Fin (m + m) → ℝ := fun _ => 1
      let em : Fin m → ℝ := fun _ => 1
      optimalValue A 0 e = ((0 : ℝ) : EReal) ∧
      ∀ α ≥ 0, boxWorst A 0 e 0 em 0 α =
        sSup {v : EReal | ∃ y : Fin m → ℝ,
          (∀ i, -1 ≤ M.vecMul y i ∧ M.vecMul y i ≤ 1) ∧
          v = ((α * ∑ i, |y i| : ℝ) : EReal)}) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (Rc : Fin n → ℝ), (∀ j, 0 ≤ Rc j) → IsRegular A b c →
      ∃ (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
        IsOptBasis A b c B x y ∧
        (∀ B' x' y', IsOptBasis A b c B' x' y' →
          dwVal x' y' 0 0 Rc ≤ dwVal x y 0 0 Rc) ∧
        (∀ x' ∈ feasible A b, ((dotProduct c x' : ℝ) : EReal) = optimalValue A b c →
          dotProduct x' Rc ≤ dwVal x y 0 0 Rc)) ∧
    -- (8) Inequality form (lpTypC) worst-case identity and corrected R_b = b >= 0 sign (Sec. 2.5)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (α : ℝ),
      NonnegRadii RA Rb Rc → 0 ≤ α →
      ineqWorst A b c RA Rb Rc α = ineqOptVal (A + α • RA) (b - α • Rb) (c + α • Rc)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (v : ℝ),
      (∀ i, 0 ≤ b i) → ineqOptVal A b c = ((v : ℝ) : EReal) →
      (∀ α, 0 ≤ α → α < 1 → ineqWorst A b c 0 b 0 α = (((1 - α) * v : ℝ) : EReal)) ∧
      HasDerivWithinAt (fun α => (ineqWorst A b c 0 b 0 α).toReal) (-v) (Set.Ici 0) 0) := by
  sorry

end OMA.S_arxiv_2307_06733_c2
