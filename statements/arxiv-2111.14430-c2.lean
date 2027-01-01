-- corrects: arxiv-2111.14430
import Mathlib

/-!
# Positive autoconvolution I-divergence minimization, lifting, and alternating minimization

Source: https://arxiv.org/abs/2111.14430 (Lorenzo Finesso and Peter Spreij,
The inverse problem of positive autoconvolution, Sections 2-4: Problem 2.2,
Propositions 2.3 and 2.4, Example 2.6, Problems 3.1 and 3.2, Lemmas 3.3 and 3.5,
Proposition 3.8, Algorithm 4.1, Remark 4.2, Proposition 4.3, Lemmas 4.4 and 4.5,
Propositions 4.6, 4.8, and 4.9, and the Hessian factorization of Section 4.3).
Credit: @yhay81.

Why this corrected edition exists: the parent statement `statements/arxiv-2111.14430.lean`
formalizes only the algebraic mass identity (first half of Proposition 2.4) and parts (ii)
and (iv) of Proposition 4.3 for a single step of Algorithm 4.1, omitting the I-divergence
minimization problem (Problem 2.2), existence of a minimizer, lifting, Pythagorean identities,
monotonicity, Pinsker bound, limit-point and Kuhn-Tucker analysis, and the exact m = 1 case.

This statement includes the parent theorem verbatim as its first conjunct, and then states:
1. Proposition 2.4 (mass identity for arbitrary real signals and optimality normalization
   (sum x*_j)^2 = sum y_i for every minimizer of Problem 2.2, correcting the source typo
   that writes upper limit 2m instead of m on sum x_i in (5) and (6)).
2. Example 2.6 and Remark 4.2 (for m = 1 and sum y_i > 0, the unique global minimizer
   x* = ((2 y_0 + y_1)/(2c), (2 y_2 + y_1)/(2c)), the exact-match criterion y_1^2 = 4 y_0 y_2,
   and one-step convergence of Algorithm 4.1 from any strictly positive starting point).
3. Lemmas 3.3 and 3.5 (lifted matrix spaces Y and W, explicit partial minimizers Y*(W) and
   W*(Y), both Pythagorean identities, the fallback identity I(Y* || W) = I(y || x * x), and
   symmetry of Y*(W)).
4. Proposition 2.3 and Proposition 3.8 (existence of a global minimizer of Problem 2.2 on the
   feasible nonnegative cone, and equality of the minimum values of Problem 2.2 and the lifted
   double minimization over Y and W; the case y = 0 is handled directly by x* = 0).
5. Proposition 4.3 (i)-(vii) for all iterates of Algorithm 4.1 from a feasible starting point
   (with positivity hypothesis that every index j has some l with y_{l+j} > 0, simplex
   membership for t >= 1, the exact descent identity I(y || x^t * x^t) - I(y || x^{t+1} * x^{t+1})
   = I(Y^t || Y^{t+1}) + I(W^{t+1} || W^t) >= 0 and vanishing of I(W^{t+1} || W^t), exact-match
   fixed points, the gradient-update formula (24) for x^t in the simplex, stationary fixed
   points, and coordinate monotonicity from the sign of the gradient).
6. Lemma 4.4 (I(W^{t+1} || W^t) = 2c I(x^{t+1} || x^t), Pinsker bound
   sum |x^{t+1}_i - x^t_i| <= sqrt(I(W^{t+1} || W^t)), and asymptotic vanishing of both),
   Lemma 4.5 (every limit point of the iterates is a fixed point of Algorithm 4.1), and
   Proposition 4.6 (telescoping descent identity correcting the source typo I(Y^{k+1} || Y^k)
   to I(Y^k || Y^{k+1}), and constancy of I(y || x^inf * x^inf) across all limit points).
7. Proposition 4.8 (exact Kuhn-Tucker conditions for every global minimizer of Problem 2.2,
   for every convergent limit of Algorithm 4.1, and the stationarity clause x^inf_j > 0 ->
   grad_j I(x^inf) = 0 for every limit point; plus, whenever liminf x^t_j = 0, existence of
   a limit point x' with x'_j = 0 and grad_j I(x') >= 0. This avoids the unproved step in the
   source proof that identifies a subsequence limit of local minima x^{L_k} with an arbitrary
   limit point x^inf when multiple limit points exist, and avoids the reversed inequalities on
   [L_k, U_k) and [U_k, L_{k+1}) in the source text).
8. Proposition 4.9 (if I(x^inf || x^t) is nonincreasing in t for a limit point x^inf, then
   x^t converges to x^inf, which is the unique limit point and a Kuhn-Tucker point).
9. Section 4.3 Hessian factorization: explicit partial derivatives grad_j I(x) and H_{ij}(x)
   = P_{ij}(x) + 2 (1 - y_{i+j} / (x * x)_{i+j}), and positive definiteness of P(x) when
   either x_0 > 0 and y_0..y_m > 0, or x_m > 0 and y_m..y_{2m} > 0.

Conventions: signals are functions `Nat -> Real` using indices `0..m` (for `x`) and `0..2m`
(for `y`), matching the parent file. Finite I-divergence is defined via `u * Real.log (u / v)
- u + v` together with explicit support-domination predicates (`DomVec`, `DomMat`) that
rule out `u > 0, v = 0`, matching the extended-real convention in Section 2 where such pairs
have value `+infinity`.

Not covered: Problem 2.1 (full-length autoconvolution), connectedness of the limit-point set
(Remark 4.7), the Morse-theory isolated-critical-point proposition (Proposition 4.10), and the
numerical experiments in Section 5.
-/

namespace OMA.S_arxiv_2111_14430_c2

/-- The autoconvolution of the signal `x = (x_0, ..., x_m)`: the entry `i` is the sum of
`x a * x b` over `a, b ≤ m` with `a + b = i`. -/
noncomputable def autoconv (m : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), if a + b = i then x a * x b else 0

/-- The update map of Algorithm 4.1 (equation (21)) for the data `y = (y_0, ..., y_2m)`, with
`c = sqrt (y_0 + ... + y_2m)`. -/
noncomputable def update (m : ℕ) (y x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j * (1 / Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)) *
    ∑ l ∈ Finset.range (m + 1), x l * y (l + j) / autoconv m x (l + j)

/-- The `t`-th iterate of Algorithm 4.1 starting from `x0`. -/
noncomputable def iter (m : ℕ) (y x0 : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => x0
  | t + 1 => update m y (iter m y x0 t)

/-- Scalar I-divergence summand `u log(u / v) - u + v`. -/
noncomputable def idivTerm (u v : ℝ) : ℝ :=
  u * Real.log (u / v) - u + v

/-- Vector I-divergence `I(u || v)` over indices `0..n-1`. -/
noncomputable def idivVec (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, idivTerm (u i) (v i)

/-- The objective `I(y || x * x)` of Problem 2.2. -/
noncomputable def obj (m : ℕ) (y x : ℕ → ℝ) : ℝ :=
  idivVec (2 * m + 1) y (autoconv m x)

/-- Matrix I-divergence `I(M || N)` over the band `0 ≤ j ≤ m`, `j ≤ i ≤ j + m`. -/
noncomputable def idivMat (m : ℕ) (M N : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j (j + m), idivTerm (M i j) (N i j)

/-- Finite-divergence domination predicate for vectors of length `n`. -/
def DomVec (n : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∀ i < n, 0 < u i → 0 < v i

/-- Feasibility (nonnegative and finite objective) for Problem 2.2. -/
def Feas (m : ℕ) (y x : ℕ → ℝ) : Prop :=
  (∀ j ≤ m, 0 ≤ x j) ∧ DomVec (2 * m + 1) y (autoconv m x)

/-- Nonnegative simplex `S = {x ∈ ℝ_+^{m+1} : ∑_{j=0}^m x_j = sqrt (∑_{i=0}^{2m} y_i)}`. -/
def InSimplex (m : ℕ) (y x : ℕ → ℝ) : Prop :=
  (∀ j ≤ m, 0 ≤ x j) ∧
    ∑ j ∈ Finset.range (m + 1), x j = Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)

/-- Band support condition `0 ≤ j ≤ m` and `j ≤ i ≤ j + m`. -/
abbrev InBand (m i j : ℕ) : Prop :=
  j ≤ m ∧ j ≤ i ∧ i ≤ j + m

/-- Lifted data space `𝒴` from Section 3. -/
def InY (m : ℕ) (y : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, 0 ≤ Y i j) ∧
  (∀ i j, ¬ InBand m i j → Y i j = 0) ∧
  (∀ i ≤ 2 * m, ∑ j ∈ Finset.range (m + 1), Y i j = y i)

/-- Finite-divergence domination predicate on the band for lifted matrices. -/
def DomMat (m : ℕ) (M N : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, InBand m i j → 0 < M i j → 0 < N i j

/-- Lifted factor matrix `W(x) ∈ 𝒲` from Section 3. -/
def liftW (m : ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if InBand m i j then x (i - j) * x j else 0

/-- Explicit minimizer `Y*(W)` of Problem 3.1 (Lemma 3.3, equation (7)). -/
noncomputable def liftY (m : ℕ) (y x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if InBand m i j then (x (i - j) * x j / autoconv m x i) * y i else 0

/-- Marginal sum `Ŷ_j` from Lemma 3.5 (equation (12)). -/
def yHat (m : ℕ) (Y : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (m + 1), Y (l + j) l) + ∑ i ∈ Finset.Icc j (j + m), Y i j

/-- Explicit minimizing signal `x*(Y)` of Problem 3.2 (Lemma 3.5, equation (11)). -/
noncomputable def xStarOfY (m : ℕ) (y : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  yHat m Y j / (2 * Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i))

/-- Explicit partial derivative `∇_j I(x)` from equation (4). -/
noncomputable def gradJ (m : ℕ) (y x : ℕ → ℝ) (j : ℕ) : ℝ :=
  2 * ∑ l ∈ Finset.range (m + 1), (-x l * (y (l + j) / autoconv m x (l + j)) + x l)

/-- Kuhn-Tucker optimality conditions for Problem 2.2 on `ℝ_+^{m+1}`. -/
def IsKKT (m : ℕ) (y x : ℕ → ℝ) : Prop :=
  Feas m y x ∧
  (∀ j ≤ m, 0 < x j → gradJ m y x j = 0) ∧
  (∀ j ≤ m, x j = 0 → 0 ≤ gradJ m y x j)

/-- The matrix `P(x)` in the Hessian factorization `H(x) = P(x) + 2(1 1ᵀ - R(x))` of
Section 4.3, with out-of-range coordinates of `x` treated as `0`. -/
noncomputable def hessP (m : ℕ) (y x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  4 * ∑ k ∈ Finset.range (2 * m + 1),
    (y k / (autoconv m x k) ^ 2) *
      (if i ≤ k ∧ k - i ≤ m then x (k - i) else 0) *
      (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)

/-- The full Hessian matrix `H(x)` from Section 4.3. -/
noncomputable def hessH (m : ℕ) (y x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  hessP m y x i j + 2 * (1 - y (i + j) / autoconv m x (i + j))

/-- Convergence of a sequence of signals on indices `0..m`. -/
def SeqTendsto (m : ℕ) (u : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ j ≤ m, Filter.Tendsto (fun t => u t j) Filter.atTop (nhds (x j))

/-- Being a limit point of a sequence of signals on indices `0..m`. -/
def IsLimitPt (m : ℕ) (u : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqTendsto m (fun k => u (φ k)) x

theorem main :
    -- (0) Parent statement verbatim
    (∀ (m : ℕ) (x y : ℕ → ℝ),
      (∑ i ∈ Finset.range (2 * m + 1), autoconv m x i = (∑ j ∈ Finset.range (m + 1), x j) ^ 2) ∧
      ((∀ j ≤ m, 0 < x j) → (∀ i ≤ 2 * m, 0 ≤ y i) →
        (∀ j ≤ m, 0 ≤ update m y x j) ∧
        (∑ j ∈ Finset.range (m + 1), update m y x j =
          Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)) ∧
        ((∀ i ≤ 2 * m, y i = autoconv m x i) → ∀ j ≤ m, update m y x j = x j))) ∧
    -- (1) For every m and nonnegative data y -
    (∀ (m : ℕ) (y : ℕ → ℝ) (hy : ∀ i ≤ 2 * m, 0 ≤ y i),
      let c := Real.sqrt (∑ i ∈ Finset.range (2 * m + 1), y i)
      -- (1a) Proposition 2.3 - Problem 2.2 admits a global minimizer.
      (∃ xs : ℕ → ℝ, Feas m y xs ∧ ∀ x, Feas m y x → obj m y xs ≤ obj m y x) ∧
      -- (1b) Proposition 2.4 (eq. (6)) - every global minimizer has mass c and autoconv mass sum y.
      (∀ xs, Feas m y xs → (∀ x, Feas m y x → obj m y xs ≤ obj m y x) →
        ∑ i ∈ Finset.range (2 * m + 1), autoconv m xs i = ∑ i ∈ Finset.range (2 * m + 1), y i ∧
        ∑ j ∈ Finset.range (m + 1), xs j = c) ∧
      -- (1c) Remark 2.5 - I(y || x*x) = 0 iff y = x*x on [0..2m].
      (∀ x, Feas m y x → (obj m y x = 0 ↔ ∀ i ≤ 2 * m, autoconv m x i = y i)) ∧
      -- (1d) Lemma 3.3 (eqs. (7)-(9)) and Remark 3.4 (symmetry).
      (∀ x, Feas m y x →
        InY m y (liftY m y x) ∧
        (∀ l ≤ m, ∀ j ≤ m, liftY m y x (j + l) l = liftY m y x (j + l) j) ∧
        obj m y x = idivMat m (liftY m y x) (liftW m x) ∧
        (∀ Y, InY m y Y → DomMat m Y (liftW m x) →
          idivMat m Y (liftW m x) =
            idivMat m Y (liftY m y x) + idivMat m (liftY m y x) (liftW m x) ∧
          obj m y x ≤ idivMat m Y (liftW m x))) ∧
      -- (1e) Lemma 3.5 (eqs. (11)-(13)) - explicit minimizer and Pythagorean identity for Problem 3.2.
      (0 < c → ∀ Y, InY m y Y →
        InSimplex m y (xStarOfY m y Y) ∧
        ∀ x, (∀ j ≤ m, 0 ≤ x j) → DomMat m Y (liftW m x) →
          idivMat m Y (liftW m x) =
            idivMat m Y (liftW m (xStarOfY m y Y)) +
              idivMat m (liftW m (xStarOfY m y Y)) (liftW m x) ∧
          idivMat m Y (liftW m (xStarOfY m y Y)) ≤ idivMat m Y (liftW m x)) ∧
      -- (1f) Proposition 3.8 - equivalence of Problem 2.2 and lifted double minimization.
      (∀ xs, Feas m y xs → (∀ x, Feas m y x → obj m y xs ≤ obj m y x) →
        (∀ Y, InY m y Y → ∀ x, (∀ j ≤ m, 0 ≤ x j) → DomMat m Y (liftW m x) →
          obj m y xs ≤ idivMat m Y (liftW m x)) ∧
        (∃ Y, InY m y Y ∧ DomMat m Y (liftW m xs) ∧ idivMat m Y (liftW m xs) = obj m y xs)) ∧
      -- (1g) Proposition 4.3 (i)-(vii), Lemma 4.4, Lemma 4.5, Propositions 4.6, 4.8, 4.9.
      (0 < c → ∀ x0, Feas m y x0 →
        let x := iter m y x0
        let Yt := fun t => liftY m y (x t)
        let Wt := fun t => liftW m (x t)
        -- (i) Strict positivity when x0 > 0 and every index meets the support of y
        ((∀ j ≤ m, 0 < x0 j) → (∀ j ≤ m, ∃ l ≤ m, 0 < y (l + j)) →
          ∀ t, ∀ j ≤ m, 0 < x t j) ∧
        -- (ii) Simplex membership for all t >= 1 and feasibility preservation
        (∀ t, Feas m y (x t)) ∧
        (∀ t, 1 ≤ t → InSimplex m y (x t)) ∧
        -- (iii) Exact Pythagorean descent identity and asymptotic vanishing of I(W^{t+1}||W^t)
        (∀ t, obj m y (x t) - obj m y (x (t + 1)) =
          idivMat m (Yt t) (Yt (t + 1)) + idivMat m (Wt (t + 1)) (Wt t) ∧
          obj m y (x (t + 1)) ≤ obj m y (x t)) ∧
        Filter.Tendsto (fun t => idivMat m (Wt (t + 1)) (Wt t)) Filter.atTop (nhds 0) ∧
        -- (iv) Exact matches are fixed points
        (∀ t, (∀ i ≤ 2 * m, autoconv m (x t) i = y i) → ∀ j ≤ m, x (t + 1) j = x t j) ∧
        -- (v)-(vii) Gradient form (24) on the simplex, stationary fixed points, monotonicity
        (∀ t, 1 ≤ t → ∀ j ≤ m, x (t + 1) j = x t j * (1 - gradJ m y (x t) j / (2 * c))) ∧
        (∀ t, 1 ≤ t → ∀ j ≤ m, gradJ m y (x t) j = 0 → x (t + 1) j = x t j) ∧
        (∀ t, 1 ≤ t → ∀ j ≤ m, 0 < x t j →
          (0 < gradJ m y (x t) j → x (t + 1) j < x t j) ∧
          (gradJ m y (x t) j < 0 → x t j < x (t + 1) j)) ∧
        -- Lemma 4.4 (i)-(iii)
        (∀ t, 1 ≤ t → idivMat m (Wt (t + 1)) (Wt t) = 2 * c * idivVec (m + 1) (x (t + 1)) (x t)) ∧
        (∀ t, 1 ≤ t →
          ∑ j ∈ Finset.range (m + 1), |x (t + 1) j - x t j| ≤
            Real.sqrt (idivMat m (Wt (t + 1)) (Wt t))) ∧
        Filter.Tendsto (fun t => idivVec (m + 1) (x (t + 1)) (x t)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t => ∑ j ∈ Finset.range (m + 1), |x (t + 1) j - x t j|)
          Filter.atTop (nhds 0) ∧
        -- Existence of a limit point
        (∃ xi, IsLimitPt m x xi) ∧
        -- Lemma 4.5 - every limit point is feasible and a fixed point of Algorithm 4.1
        (∀ xi, IsLimitPt m x xi →
          Feas m y xi ∧ InSimplex m y xi ∧ ∀ j ≤ m, update m y xi j = xi j) ∧
        -- Proposition 4.6 - telescoping identity (corrected order) and constant limit-point value
        (∀ t T, t ≤ T → obj m y (x t) - obj m y (x T) =
          ∑ k ∈ Finset.Ico t T, (idivMat m (Yt k) (Yt (k + 1)) + idivMat m (Wt (k + 1)) (Wt k))) ∧
        (∀ xi xi', IsLimitPt m x xi → IsLimitPt m x xi' → obj m y xi = obj m y xi') ∧
        -- Proposition 4.8 - stationarity on positive coords; boundary limit-point clause;
        -- full KKT when the iterates converge
        (∀ xi, IsLimitPt m x xi → ∀ j ≤ m, 0 < xi j → gradJ m y xi j = 0) ∧
        (∀ j ≤ m, (∀ k : ℕ, ∃ t ≥ k, x t j < 1 / ((k : ℝ) + 1)) →
          (∀ t, 0 < x t j) →
          ∃ xi', IsLimitPt m x xi' ∧ xi' j = 0 ∧ 0 ≤ gradJ m y xi' j) ∧
        ((∀ j ≤ m, 0 < x0 j) → ∀ xi, SeqTendsto m x xi → IsKKT m y xi) ∧
        -- Proposition 4.9 - monotone I(x^inf || x^t) implies full convergence to a KKT point
        (∀ xi, IsLimitPt m x xi →
          (∀ t, 1 ≤ t → idivVec (m + 1) xi (x (t + 1)) ≤ idivVec (m + 1) xi (x t)) →
          SeqTendsto m x xi ∧ ((∀ j ≤ m, 0 < x0 j) → IsKKT m y xi) ∧
            ∀ xi', IsLimitPt m x xi' → ∀ j ≤ m, xi' j = xi j)) ∧
      -- (1h) Full KKT necessary condition for every global minimizer of Problem 2.2
      (0 < c → ∀ xs, Feas m y xs → (∀ x, Feas m y x → obj m y xs ≤ obj m y x) → IsKKT m y xs) ∧
      -- (1i) Section 4.3 - gradJ and hessH are exact first and second partial derivatives,
      -- and P(x) is strictly positive definite under either support hypothesis
      (∀ x, Feas m y x →
        (∀ j ≤ m, HasDerivAt (fun t => obj m y (Function.update x j t)) (gradJ m y x j) (x j)) ∧
        (∀ i ≤ m, ∀ j ≤ m,
          HasDerivAt (fun t => gradJ m y (Function.update x i t) j) (hessH m y x i j) (x i)) ∧
        (∀ j ≤ m, gradJ m y x j =
          2 * ∑ i ∈ Finset.range (m + 1), x i * (1 - y (i + j) / autoconv m x (i + j))) ∧
        (((0 < x 0 ∧ ∀ k ≤ m, 0 < y k) ∨ (0 < x m ∧ ∀ k, m ≤ k ∧ k ≤ 2 * m → 0 < y k)) →
          ∀ v : ℕ → ℝ, (∃ i ≤ m, v i ≠ 0) →
            0 < ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
              v i * hessP m y x i j * v j))) ∧
    -- (2) Example 2.6 and Remark 4.2 - exact solution, uniqueness, exact-match criterion,
    -- and one-step convergence for m = 1
    (∀ y : ℕ → ℝ, (∀ i ≤ 2, 0 ≤ y i) → 0 < y 0 + y 1 + y 2 →
      let c := Real.sqrt (y 0 + y 1 + y 2)
      let xs : ℕ → ℝ := fun j => if j = 0 then (2 * y 0 + y 1) / (2 * c)
        else if j = 1 then (2 * y 2 + y 1) / (2 * c) else 0
      Feas 1 y xs ∧
      (∀ x, Feas 1 y x → obj 1 y xs ≤ obj 1 y x) ∧
      (∀ x, Feas 1 y x → obj 1 y x = obj 1 y xs → x 0 = xs 0 ∧ x 1 = xs 1) ∧
      ((∃ x, (∀ j ≤ 1, 0 ≤ x j) ∧ ∀ i ≤ 2, autoconv 1 x i = y i) ↔ y 1 ^ 2 = 4 * y 0 * y 2) ∧
      (∀ x0, 0 < x0 0 → 0 < x0 1 → update 1 y x0 0 = xs 0 ∧ update 1 y x0 1 = xs 1)) := by
  sorry

end OMA.S_arxiv_2111_14430_c2
