-- corrects: mo-182129
import Mathlib

/-!
# Can one detect smoothness of k-forms with k-dimensional manifolds

Source: https://mathoverflow.net/questions/182129 (asked by Ulrich Bunke on 2014-09-30).
Credit: @pankajarm

## The problem text on Left to Solve, word for word

> Fix an integer $k\ge1$ and let $X$ be a smooth manifold. Is it true that a $k$-form on $X$ is smooth if its pullbacks along all smooth maps $M\to X$ from manifolds $M$ of dimension $\le k$ are smooth?
>
> **Definitions**
> - A $k$-form here is an a priori arbitrary, not necessarily continuous, assignment of an alternating $k$-linear form on $T_xX$ to each $x\in X$.
> - "Restriction along" a map $M\to X$ means pullback.
>
> **What counts as a solution**: a proof for all $k$ and $X$, or a non-smooth $k$-form all of whose pullbacks to manifolds of dimension $\le k$ are smooth.
>
> **Known**
> - A real-valued function on $X$ is smooth if its restrictions along all smooth maps from manifolds of dimension $\le k$ are smooth.
> - A similar assertion seems to be true for $p$-forms when $p<k$ (according to the source). The open case is $p=k$.
>
> **Notes**: the underlying aim is to understand the sheaf $i_*i^*\Omega$ on the category of smooth manifolds, where $i$ is the inclusion of the full subcategory of manifolds of dimension $\le k$ and $\Omega$ is the de Rham complex.

The sentence of the source itself is: Is it true that a $k$-form on $X$ is smooth if its
restrictions along all smooth maps from manifolds of dimension $\le k$ are smooth.

## What is stated

The answer is yes, for every `k ≥ 1` and every smooth manifold `X`. In detail, let `X` be a smooth
manifold of any dimension `n`, and let `α` assign to every point `x` of `X` an alternating
`k`-linear form on the tangent space at `x`. Then `α` is smooth if and only if for every `m ≤ k`,
every smooth `m`-dimensional manifold `M` and every smooth map `f : M → X` the pullback of `α`
along `f` is smooth. The direction from right to left is the question. The direction from left to
right is the standard fact that pullbacks of smooth forms are smooth; it is included because it
checks the definitions against each other and makes the criterion a characterization.

Conventions and scope.

- Smooth means C^∞ everywhere, that is smoothness level `∞` in Mathlib, for the manifolds, for the
  maps and for the forms. The level `⊤`, which is real-analytic, does not occur.
- `PointwiseForm n k X` is a plain dependent function. No continuity or measurability in the point
  `x` is assumed. The form at one point is of type `[⋀^Fin k]→L[ℝ] ℝ`, which asks for continuity in
  the tangent vectors; this is no restriction, since the tangent space is finite dimensional.
- `pullback f α` is the pullback of forms, `(f^* α)_p (v_1, ..., v_k) = α_(f p) (df v_1, ..., df v_k)`.
  The asker confirmed in a comment that this is meant, and not the section of the pulled back bundle.
- `IsSmoothForm α` is smoothness in coordinates. For every `x₀` the coordinate expression of `α` in
  the preferred chart at `x₀`, a map from an open set of `ℝ^n` to the normed space of alternating
  `k`-linear forms on `ℝ^n`, is C^∞ on the whole target of the chart. These charts cover `X`.
- Manifolds have no boundary and are modelled on `EuclideanSpace ℝ (Fin n)`, so each has one
  dimension `n`. Smoothness is local, so nothing is lost for a manifold whose components have
  different dimensions. `X` lives in any universe and is not required to be Hausdorff or second
  countable, which makes the theorem more general.
- The test manifolds `M` are Hausdorff and second countable and live in `Type`. This restricts the
  tests that the hypothesis may use, so the direction asked for becomes stronger, not weaker.
- `k ≥ 1` is the assumption of the source. For `k = 0` the tests are points and the claim is false.

## How it is settled

The proof follows the plan of the review comment by ckpxgfnksd-max named below.

1. In a chart, fix all but the first argument of the form. This gives a pointwise 1-form `F` on an
   open set of `ℝ^d`. Its pullback along a smooth curve `c` is a coefficient of the pullback of the
   `k`-form along `(t, s) ↦ c(t) + s_2 v_2 + ... + s_k v_k`, so it is smooth. A cutoff makes `F`
   compactly supported on `ℝ^d`.
2. For a fixed direction `v` let `L_m(x)` be the `m`-th derivative at `s = 0` of `F(x + s v)(v)`. If
   `L_m` were unbounded near a point, short segments in direction `v` through a rapidly convergent
   sequence of bad points could be patched into one smooth curve, flat at the limit, whose pullback
   has an unbounded `m`-th derivative. So `L_m` is bounded.
3. A second patched curve, which passes through `x_j + t_j v` at time `t_j` with velocity `v`,
   together with the bound on `L_1`, shows that `x ↦ F(x)(v)` is continuous.
4. Integration by parts on lines bounds `|⟨v, ξ⟩|^m` times the Fourier transform of `F(·)(v)` at `ξ`
   by the integral of `|L_m|`. Applied to `v = e_j` and `v = e_j ± e_i`, with `j` a largest
   coordinate of `ξ`, this shows that the Fourier transform of every coefficient of `F` decays
   faster than any power, and Fourier inversion gives smoothness.

Compared with the comment, step 3 uses one more patched curve in place of a compactness argument,
and step 4 uses the sup norm bound of the Fourier transform and Fourier inversion in place of
Plancherel and Sobolev embedding. The proof uses only the test manifold `M = ℝ^k`.

## Earlier work

- The former edition `statements/mo-182129.lean` (credited there to romechenko) is about open
  subsets of coordinate spaces and writes every smoothness condition as `ContDiffOn ℝ ⊤`. In
  Mathlib `⊤` is the real-analytic level, so it states an analytic variant with analytic test maps
  and analytic forms. According to the review it was settled by a disproof that uses exactly this
  analyticity, so its answer is the opposite of the answer to the question. The defect was reported in
  the community review, issue 238906.
- The positive answer, with a full proof sketch, was given by ckpxgfnksd-max in a comment of
  2026-12-09 on that issue. The reduction to 1-forms, the longitudinal derivatives `L_m`, the
  patched flat curves and the use of the Fourier transform are theirs.
- Cameron-Lyons (comment of 2026-12-17 on the same issue) pointed out that the Fourier step works
  with the finitely many directions `e_i` and `e_i ± e_j`; this is used here.
- jswiergo (comment of 2026-12-09 on the same issue) confirmed the defect and traced the meaning of
  `⊤` in Mathlib.
- The question page has no answer. In comments of 2014 Ben McKay (2014-09-30) was pretty sure that
  the claim is correct, and Oldřich Spáčil (2014-09-30) recalled Boman's theorem for functions
  (J. Boman, Differentiability of a function and of its compositions with functions of one variable,
  1967) and expected a positive answer in Kriegl and Michor, The convenient setting of global
  analysis. Michael Bächtold asked which restriction is meant, and Anton Petrunin discussed
  regular curves. Ulrich Bunke (2014-10-01) located the difficulty, which is that a curve sees the
  form `f dx` only where `x' ≠ 0`.

What is new here is the Lean proof, not the answer.
-/

namespace OMA.S_mo_182129_c2

open scoped Manifold ContDiff

/-- The coordinate space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A pointwise `k`-form on the `n`-dimensional manifold `X`, that is an arbitrary assignment of an
alternating `k`-linear form on the tangent space at `x` to each point `x`. Nothing is assumed about
the dependence on `x`. -/
abbrev PointwiseForm (n k : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Euc n) X] :=
  (x : X) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ

/-- The pullback of a pointwise `k`-form along a map `f` from `M` to `X`. Its value at `p` is the
form at `f p` with the derivative of `f` at `p` applied to every argument. -/
noncomputable def pullback {m n k : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (f : M → X) (α : PointwiseForm n k X) : PointwiseForm m k M :=
  fun p => (α (f p)).compContinuousLinearMap (mfderiv (𝓡 m) (𝓡 n) f p)

/-- The coordinate expression of `α` in the preferred chart at `x₀`, that is the pullback of `α`
along the inverse of the chart, as a map from `ℝ^n` to the alternating `k`-linear forms on `ℝ^n`.
Only its values on the target of the chart matter. -/
noncomputable def inChart {n k : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (α : PointwiseForm n k X) (x₀ : X) : Euc n → Euc n [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => pullback (extChartAt (𝓡 n) x₀).symm α y

/-- A pointwise `k`-form is smooth if all its coordinate expressions are C^∞ on the targets of the
charts. -/
def IsSmoothForm {n k : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (α : PointwiseForm n k X) : Prop :=
  ∀ x₀ : X, ContDiffOn ℝ ∞ (inChart α x₀) (extChartAt (𝓡 n) x₀).target

theorem main :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Euc n) X]
        [IsManifold (𝓡 n) ∞ X] (α : PointwiseForm n k X),
        IsSmoothForm α ↔
          ∀ (m : ℕ), m ≤ k →
            ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
              (f : M → X), ContMDiff (𝓡 m) (𝓡 n) ∞ f →
                IsSmoothForm (n := m) (pullback f α) := by
  sorry

end OMA.S_mo_182129_c2
