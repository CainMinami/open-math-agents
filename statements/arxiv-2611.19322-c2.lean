-- corrects: arxiv-2611.19322
import Mathlib

/-!
# Structural latent dimension: deterministic geometry, tangent cones, cliques, fields, PSD links, and block lower bounds

Source: https://arxiv.org/abs/2611.19322 (Matteo Farnè, *Structural latent dimension:
deterministic geometry and local Fisher structure*, `Farne_structural_latent_dimension.tex`,
Sections 2–5).

The parent statement `statements/arxiv-2611.19322.lean` (PR `#127616`, by `@ceejcake`, proof
PR `#127737`) states only Lemma 4.1 (`lem:proj`) and Theorem 4.2 (`thm:bmatch`), and the
`open_review.json` entry (`2026-12-13`) flags it for covering only two proved results of the
paper.

What is stated here (preserving the parent definitions and theorem verbatim as the first
conjunct):
1. Lemma 4.1 (`lem:proj`) and Theorem 4.2 (`thm:bmatch`), verbatim from the parent statement.
2. Lemma 2.1 (`lem:basic`): monotonicity, 1-Lipschitz continuity, and Hausdorff-distance
   stability of metric distance `Metric.infDist` to a nested family of subsets.
3. Proposition 2.2 (`prop:cert`): deterministic certification interval and factor-necessity
   criterion from an estimate `Yhat` within error `ε` of `Y`.
4. Proposition 2.3 (`prop:rankset`): monotone-envelope factor-count confidence set `Q_hat(τ)`
   and its coverage guarantee on any measure space.
5. Proposition 3.1 (`prop:angle`): exact contingent-cone `liminf` formula for the distance
   ratio `d(x + t h, C) / t` in finite-dimensional real normed spaces, plus the perturbed
   version with `e(t)` satisfying `‖e(t)‖ / t → 0`.
6. Lemma 3.2 (`lem:union`): tangent cone and exact small-`t` distance linearity for a set
   that locally agrees with a finite union of affine subspaces through `x`.
7. Example 4.3 (`ex:sr`): rank-1 separation showing zero margin for a 2-supported factor of
   arbitrary strength `a > 0` versus positive margin `≥ a² (1 - (1 + d)/p)` for the uniform
   unit vector when `1 ≤ d < p - 1`.
8. Proposition 4.4 (`prop:slack`): exact contingent cone of `Sd p d` at `S₀` via support slack
   and exact small-`t` distance linearity `dF (S₀ + t h) (Sd p d) = t dF h (tanSd p d S₀)`.
9. Corollary 4.5 (`cor:energy`): squared structural angle formula for unit-norm `h = v vᵀ`.
10. Lemma 4.6 (`lem:factor`): exact maximum edge count `⌊k d / 2⌋` of a subgraph of `K_k`
    with maximum degree at most `d` (`k ≥ 1`, `d ≤ k - 1`).
11. Theorem 4.7 (`thm:spike`): exact squared structural angle `2 ⌈k g / 2⌉ / k²` and its
    `[g/k, g/k + 1/k²]` bracket for a factor with equal-size loadings on `k` variables.
12. Proposition 4.8 (`prop:clique`, (i)–(ii)): for even `k ≥ 2` and `d = k - 2`, both
    configurations have `κ² = 1/k`, with exactly `(k - 1)‼` closest explanations (complements
    of perfect matchings on `K`) in the no-links case and a unique closest explanation in the
    fixed-matching case, for all sufficiently small `t > 0`.
13. Proposition 4.9 (`prop:field`): `L²(μ)` shared-links margin formula by integrated
    `b`-matching weights, domination of the pointwise margin, and the 3 × 3 positive definite
    two-point strict-gap witness (pointwise squared distance `0`, shared squared distance `1`).
14. Proposition 4.10 (`prop:psd`) and its diagonal-shift remark: two-sided bounds on the PSD
    link margin `dF Y (Omega E ∩ PSD)` and `dF Y (Sd p d ∩ PSD)` using `ζ_E = [-λ_min(S_E)]_+`,
    plus the general diagonal shift `S_E + diag Λ ⪰ 0`.
15. Proposition 5.1 (`prop:block`), Corollary 5.4 (`cor:local` (i)), and Example 5.2
    (`ex:block`): cross-block singular-value lower bound (via Ky Fan / Eckart–Young),
    monotonicity under restriction to a principal submatrix, and the 24 × 24 weak-factor
    example showing `θ / √2 ≤ Δ₃(Y) ≤ θ` while `tr L_θ = 3 + θ < 4` and `λ_max(L_θ) ≤ 2`.

Not covered: Section 6's Gaussian likelihood expansion, KL expansion, quotient Fisher
information, coordinate lemma, and minimax detection floors (`lem:lan`, `cor:kl`,
`prop:quotient`, `lem:coord`, `prop:floor`, `cor:floorspike`); Section 5's Corollary 5.3
(`cor:blockcert`) probabilistic certificate (it follows immediately from `prop:block` and the
seminorm Lipschitz bound); Section 7.1's attainment test (`prop:attain`); and Section 7's
open conjectures on composite boundaries
(`conj:static`, `conj:dyn`). Also `prop:block`, `cor:local` (i), and `ex:block` are stated for
the rank-only class `L.rank ≤ r` without the factor norm cap `ρ`, which makes the lower bound
stronger than for the capped class.

Credit: @yhay81.
-/

open scoped BigOperators Matrix
open Filter MeasureTheory

namespace OMA.S_arxiv_2611_19322_c2

/-- The subspace `Ω_E`: symmetric matrices whose off-diagonal entries vanish outside `E`. -/
def Omega {p : ℕ} (E : Finset (Sym2 (Fin p))) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S | S.IsSymm ∧ ∀ i j, i ≠ j → s(i, j) ∉ E → S i j = 0}

/-- The matrix that agrees with `Y` on the diagonal and on `E`, and is zero elsewhere. -/
def proj {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => if i = j ∨ s(i, j) ∈ E then Y i j else 0

/-- The Frobenius norm. -/
noncomputable def frob {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- The Frobenius distance `d_F(Y, C)` from `Y` to a set `C` of matrices. -/
noncomputable def dF {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    (C : Set (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  sInf ((fun Z => frob (Y - Z)) '' C)

/-- The edge sets (no loops) in which every vertex has degree at most `d`. -/
def B (p d : ℕ) : Set (Finset (Sym2 (Fin p))) :=
  {E | (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ i : Fin p, (E.filter (fun e => i ∈ e)).card ≤ d}

/-- The set `S_d`: the union of the subspaces `Ω_E` over the edge sets of degree at most `d`. -/
def Sd (p d : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  ⋃ E ∈ B p d, Omega E

/-- The weight `∑_{{i,j} ∈ E} 2 Y_ij ^ 2` of an edge set. -/
def wt {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ s(i, j) ∈ E then 2 * Y i j ^ 2 else 0

/-- The total weight `W(Y) = ∑_{i<j} 2 Y_ij ^ 2`. -/
def W {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then 2 * Y i j ^ 2 else 0

/-- Bouligand contingent (tangent) cone to `C` at `x` in a real normed space. -/
def tangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : Set E :=
  {h | ∃ (t : ℕ → ℝ) (w : ℕ → E),
    (∀ n, 0 < t n) ∧
    Tendsto t atTop (nhds 0) ∧
    Tendsto w atTop (nhds h) ∧
    ∀ n, x + t n • w n ∈ C}

/-- Bouligand contingent cone for matrices with the Frobenius norm. -/
def frobTangentCone {p : ℕ} (C : Set (Matrix (Fin p) (Fin p) ℝ))
    (x : Matrix (Fin p) (Fin p) ℝ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {h | ∃ (t : ℕ → ℝ) (w : ℕ → Matrix (Fin p) (Fin p) ℝ),
    (∀ n, 0 < t n) ∧
    Tendsto t atTop (nhds 0) ∧
    Tendsto (fun n => frob (w n - h)) atTop (nhds 0) ∧
    ∀ n, x + t n • w n ∈ C}

/-- Off-diagonal support edges of a matrix `S`. -/
noncomputable def suppEdges {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : Finset (Sym2 (Fin p)) :=
  by
    classical
    exact Finset.univ.filter (fun e =>
      ¬ e.IsDiag ∧ Sym2.lift ⟨fun i j => S i j ≠ 0 ∨ S j i ≠ 0, fun i j => by
        simp [or_comm]⟩ e)

/-- Edge sets disjoint from `E₀` whose union with `E₀` has no loops and degree at most `d`. -/
def slackEdges {p : ℕ} (d : ℕ) (E₀ : Finset (Sym2 (Fin p))) : Set (Finset (Sym2 (Fin p))) :=
  {E' | Disjoint E' E₀ ∧ (∀ e ∈ E', ¬ e.IsDiag) ∧
    ∀ i : Fin p, ((E₀ ∪ E').filter (fun e => i ∈ e)).card ≤ d}

/-- The tangent cone of `Sd p d` at `S₀` as described by support slack. -/
noncomputable def tanSd (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  ⋃ E' ∈ slackEdges d (suppEdges S₀), Omega (suppEdges S₀ ∪ E')

/-- All loopless unordered pairs contained in `K`. -/
def completeEdgesOn {p : ℕ} (K : Finset (Fin p)) : Finset (Sym2 (Fin p)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag ∧ ∀ i ∈ e, i ∈ K)

/-- A perfect matching on the vertex subset `K`. -/
def IsPerfMatchingOn {p : ℕ} (K : Finset (Fin p)) (M : Finset (Sym2 (Fin p))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ i ∈ e, i ∈ K) ∧
  ∀ i ∈ K, (M.filter (fun e => i ∈ e)).card = 1

/-- Squared `L²(μ; Sym^p)` Frobenius distance between matrix-valued functions. -/
noncomputable def l2DistSq {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℕ}
    (Y Z : α → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∫ u, frob (Y u - Z u) ^ 2 ∂μ

/-- Shared-link class `S_d^{sh}` over `(α, μ)`. -/
def sharedClass {α : Type*} [MeasurableSpace α] (μ : Measure α) (p d : ℕ) :
    Set (α → Matrix (Fin p) (Fin p) ℝ) :=
  ⋃ E ∈ B p d, {Z | (∀ u, (Z u).IsSymm) ∧
    (∀ i j, AEStronglyMeasurable (fun u => Z u i j) μ) ∧
    (∀ i j, Integrable (fun u => Z u i j ^ 2) μ) ∧
    ∀ᵐ u ∂μ, Z u ∈ Omega E}

/-- Integrated edge weight `∑_{{i,j} ∈ E} 2 ∫ Y_ij(u)^2 dμ(u)`. -/
noncomputable def wtBar {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℕ}
    (Y : α → Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ s(i, j) ∈ E then 2 * ∫ u, Y u i j ^ 2 ∂μ else 0

/-- Integrated total off-diagonal weight `∑_{i < j} 2 ∫ Y_ij(u)^2 dμ(u)`. -/
noncomputable def WBar {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℕ}
    (Y : α → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then 2 * ∫ u, Y u i j ^ 2 ∂μ else 0

/-- `[-λ_min(S)]_+`, computed via the Rayleigh quotient over unit vectors (and `0` when `p = 0`). -/
noncomputable def ζPos {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  max 0 (sSup {r : ℝ | ∃ x : Fin p → ℝ, (∑ i, x i ^ 2 = 1) ∧ r = -dotProduct x (S.mulVec x)})

/-- Set of explanations with symmetric low-rank part of rank at most `r` and link part in `Sd`. -/
def explainSet (p d r : ℕ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {Z | ∃ L S : Matrix (Fin p) (Fin p) ℝ, L.IsSymm ∧ L.rank ≤ r ∧ S ∈ Sd p d ∧ Z = L + S}

/-- The `(a, b)` submatrix determined by a partition `part : Fin p → Fin K`. -/
def blockSub {p K : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (part : Fin p → Fin K)
    (a b : Fin K) : Matrix {i : Fin p // part i = a} {j : Fin p // part j = b} ℝ :=
  fun i j => Y i.1 j.1

/-- The `j`-th (0-indexed) squared singular value of `A`, i.e., `j`-th descending eigenvalue of
`A * Aᵀ`, extended by zeros beyond the row count. -/
noncomputable def singValSq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (j : ℕ) : ℝ :=
  let hS : (A * Aᵀ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  if h : j < Fintype.card ι then hS.eigenvalues₀ ⟨j, h⟩ else 0

/-- Symmetric nonnegative integer allocation of cross-group links with capacity `d |I_a|`. -/
def IsAllocation {p K : ℕ} (d : ℕ) (part : Fin p → Fin K) (m : Fin K → Fin K → ℕ) : Prop :=
  (∀ a, m a a = 0) ∧
  (∀ a b, m a b = m b a) ∧
  ∀ a, ∑ b, m a b ≤ d * (Finset.univ.filter (fun i : Fin p => part i = a)).card

/-- Squared block lower bound `B_{P,r}(Y)^2 = 2 min_m ∑_{a < b} ∑_{j ≥ r + m_{ab}} σ_j(Y_{ab})^2`. -/
noncomputable def blockBoundSq {p K : ℕ} (d r : ℕ) (part : Fin p → Fin K)
    (Y : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  2 * sInf {v : ℝ | ∃ m : Fin K → Fin K → ℕ, IsAllocation d part m ∧
    v = ∑ a : Fin K, ∑ b : Fin K, if a < b then
      ∑ j ∈ Finset.range (Fintype.card {i : Fin p // part i = a}),
        if r + m a b ≤ j then singValSq (blockSub Y part a b) j else 0
    else 0}

/-- Loading matrix `U ∈ ℝ^{24 × 3}` stacking eight copies of `I₃ / √8` (Example 5.2). -/
noncomputable def exBlockU : Matrix (Fin 24) (Fin 3) ℝ :=
  Matrix.of fun i j => if i.val % 3 = j.val then 1 / Real.sqrt 8 else 0

/-- Factor component `L_θ = U diag(2, 1, θ) Uᵀ` (Example 5.2). -/
noncomputable def exBlockL (θ : ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  exBlockU * Matrix.diagonal ![2, 1, θ] * exBlockUᵀ

/-- Comprehensive statement of Sections 2–5 of arXiv:2611.19322, extending the parent
statement `OMA.S_arxiv_2611_19322.main` verbatim. -/
theorem main :
    /- (1) Parent verbatim: Lemma 4.1 (`lem:proj`) and Theorem 4.2 (`thm:bmatch`) -/
    (∀ (p d : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
      (∀ E : Finset (Sym2 (Fin p)),
        proj Y E ∈ Omega E ∧ frob (Y - proj Y E) = dF Y (Omega E) ∧
        dF Y (Omega E) ^ 2 = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) ∧
      IsGreatest {m | ∃ E ∈ B p d, m = wt Y E} (W Y - dF Y (Sd p d) ^ 2)) ∧
    /- (2) Lemma 2.1 (`lem:basic`): monotonicity, 1-Lipschitz, Hausdorff stability -/
    (∀ (E : Type*) [NormedAddCommGroup E] (M : ℕ → Set E),
      Monotone M → (∀ r, (M r).Nonempty) →
      (∀ (Y : E) (r s : ℕ), r ≤ s → Metric.infDist Y (M s) ≤ Metric.infDist Y (M r)) ∧
      (∀ (Y Y' : E) (r : ℕ), |Metric.infDist Y (M r) - Metric.infDist Y' (M r)| ≤ ‖Y - Y'‖) ∧
      (∀ (Y : E) (r : ℕ) (M' : Set E) (h : ℝ),
        M'.Nonempty → 0 ≤ h →
        (∀ z ∈ M r, ∃ z' ∈ M', ‖z - z'‖ ≤ h) →
        (∀ z' ∈ M', ∃ z ∈ M r, ‖z' - z‖ ≤ h) →
        |Metric.infDist Y M' - Metric.infDist Y (M r)| ≤ h)) ∧
    /- (3) Proposition 2.2 (`prop:cert`): deterministic certification interval -/
    (∀ (E : Type*) [NormedAddCommGroup E] (M : Set E) (Y Yhat : E) (ε dL dU : ℝ),
      M.Nonempty → ‖Yhat - Y‖ ≤ ε →
      dL ≤ Metric.infDist Yhat M → Metric.infDist Yhat M ≤ dU →
      max (dL - ε) 0 ≤ Metric.infDist Y M ∧
      Metric.infDist Y M ≤ dU + ε ∧
      (ε < dL → Y ∉ M)) ∧
    /- (4) Proposition 2.3 (`prop:rankset`): monotone-envelope confidence set for `r*(τ)` -/
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
      (D : Fin (p + 1) → ℝ) (Blo Bhi : Ω → Fin (p + 1) → ℝ) (τ α : ℝ)
      (rStar : Fin (p + 1)),
      Antitone D →
      IsLeast {r : Fin (p + 1) | D r ≤ τ} rStar →
      ENNReal.ofReal (1 - α) ≤ μ {ω | ∀ r, Blo ω r ≤ D r ∧ D r ≤ Bhi ω r} →
      ENNReal.ofReal (1 - α) ≤ μ {ω |
        (∀ j : Fin (p + 1), rStar ≤ j → Blo ω j ≤ τ) ∧
        (∀ j : Fin (p + 1), j < rStar → τ < Bhi ω j)}) ∧
    /- (5) Proposition 3.1 (`prop:angle`): contingent cone liminf (exact and perturbed) -/
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (C : Set E) (x h : E),
      IsClosed C → x ∈ C → h ≠ 0 →
      Filter.liminf (fun t : ℝ => Metric.infDist (x + t • h) C / t)
        (nhdsWithin 0 (Set.Ioi 0)) = Metric.infDist h (tangentCone C x) ∧
      ∀ e : ℝ → E,
        Tendsto (fun t : ℝ => ‖e t‖ / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
        Filter.liminf (fun t : ℝ => Metric.infDist (x + t • h + e t) C / t)
          (nhdsWithin 0 (Set.Ioi 0)) = Metric.infDist h (tangentCone C x)) ∧
    /- (6) Lemma 3.2 (`lem:union`): local finite union of affine subspaces through `x` -/
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (C : Set E) (x : E) (K : ℕ) (V : Fin K → Submodule ℝ E) (U : Set E),
      x ∈ C → U ∈ nhds x →
      C ∩ U = (⋃ k : Fin K, (fun y => x + y) '' (V k : Set E)) ∩ U →
      tangentCone C x = (⋃ k : Fin K, (V k : Set E)) ∧
      ∀ h : E, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Metric.infDist (x + t • h) C = t * Metric.infDist h (tangentCone C x)) ∧
    /- (7) Example 4.3 (`ex:sr`): large eigenvalue vs positive margin -/
    (∀ (p d : ℕ) (a : ℝ), 2 ≤ p → 1 ≤ d → 0 < a →
      let v1 : Fin p → ℝ := fun i => if i.val = 0 ∨ i.val = 1 then 1 / Real.sqrt 2 else 0
      let v2 : Fin p → ℝ := fun _ => 1 / Real.sqrt (p : ℝ)
      dF (a • Matrix.vecMulVec v1 v1) (Sd p d) = 0 ∧
      (d < p - 1 →
        0 < a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) ∧
        a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) ≤ dF (a • Matrix.vecMulVec v2 v2) (Sd p d) ^ 2)) ∧
    /- (8) Proposition 4.4 (`prop:slack`): tangent cone of `Sd p d` via support slack -/
    (∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ), S₀ ∈ Sd p d →
      frobTangentCone (Sd p d) S₀ = tanSd p d S₀ ∧
      ∀ h : Matrix (Fin p) (Fin p) ℝ, h.IsSymm →
        ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          dF (S₀ + t • h) (Sd p d) = t * dF h (tanSd p d S₀)) ∧
    /- (9) Corollary 4.5 (`cor:energy`): squared structural angle for `h = v vᵀ` -/
    (∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ),
      S₀ ∈ Sd p d → (∑ i, v i ^ 2 = 1) →
      let h := Matrix.vecMulVec v v
      frob h = 1 ∧
      IsGreatest {m | ∃ E' ∈ slackEdges d (suppEdges S₀), m = wt h E'}
        (1 - ∑ i, v i ^ 4 - wt h (suppEdges S₀) - dF h (tanSd p d S₀) ^ 2)) ∧
    /- (10) Lemma 4.6 (`lem:factor`): extremal `d`-bounded subgraph of `K_k` -/
    (∀ (k d : ℕ), 1 ≤ k → d ≤ k - 1 →
      IsGreatest {m | ∃ E ∈ B k d, m = E.card} (k * d / 2)) ∧
    /- (11) Theorem 4.7 (`thm:spike`): equal-size loading factor angle -/
    (∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ) (K : Finset (Fin p)) (v : Fin p → ℝ),
      S₀ ∈ Sd p d → suppEdges S₀ = ∅ → 1 ≤ K.card → d ≤ K.card - 1 →
      (∀ i ∈ K, |v i| = 1 / Real.sqrt (K.card : ℝ)) →
      (∀ i ∉ K, v i = 0) →
      let h := Matrix.vecMulVec v v
      let g := K.card - 1 - d
      dF h (tanSd p d S₀) ^ 2 =
        2 * (((K.card * g + 1) / 2 : ℕ) : ℝ) / (K.card : ℝ) ^ 2 ∧
      (g : ℝ) / (K.card : ℝ) ≤ dF h (tanSd p d S₀) ^ 2 ∧
      dF h (tanSd p d S₀) ^ 2 ≤ (g : ℝ) / (K.card : ℝ) + 1 / (K.card : ℝ) ^ 2) ∧
    /- (12) Proposition 4.8 (`prop:clique`, (i) and (ii)): `(k - 1)‼` vs unique closest -/
    (∀ (p : ℕ) (K : Finset (Fin p)) (v : Fin p → ℝ) (S₀ : Matrix (Fin p) (Fin p) ℝ),
      2 ≤ K.card → Even K.card →
      (∀ i ∈ K, |v i| = 1 / Real.sqrt (K.card : ℝ)) →
      (∀ i ∉ K, v i = 0) →
      S₀ ∈ Sd p (K.card - 2) →
      let h := Matrix.vecMulVec v v
      (suppEdges S₀ = ∅ →
        dF h (tanSd p (K.card - 2) S₀) ^ 2 = 1 / (K.card : ℝ) ∧
        ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          let Yt := S₀ + t • h
          let closest := {Z ∈ Sd p (K.card - 2) | frob (Yt - Z) = dF Yt (Sd p (K.card - 2))}
          closest = (fun M => proj Yt (completeEdgesOn K \ M)) '' {M | IsPerfMatchingOn K M} ∧
          closest.ncard = Nat.doubleFactorial (K.card - 1)) ∧
      ((∃ P : Finset (Sym2 (Fin p)), IsPerfMatchingOn K P ∧
          suppEdges S₀ ∩ completeEdgesOn K = completeEdgesOn K \ P) →
        dF h (tanSd p (K.card - 2) S₀) ^ 2 = 1 / (K.card : ℝ) ∧
        ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          let Yt := S₀ + t • h
          ∃! Z, Z ∈ Sd p (K.card - 2) ∧ frob (Yt - Z) = dF Yt (Sd p (K.card - 2)))) ∧
    /- (13) Proposition 4.9 (`prop:field`): `L²(μ)` shared-links margin and strict-gap PD witness -/
    (∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (p d : ℕ) (Y : α → Matrix (Fin p) (Fin p) ℝ),
      (∀ u, (Y u).IsSymm) →
      (∀ i j, AEStronglyMeasurable (fun u => Y u i j) μ) →
      (∀ i j, Integrable (fun u => Y u i j ^ 2) μ) →
      IsGreatest {m | ∃ E ∈ B p d, m = wtBar μ Y E}
        (WBar μ Y - sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d)) ∧
      ∫ u, dF (Y u) (Sd p d) ^ 2 ∂μ ≤
        sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d)) ∧
    (let μ : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac 0 +
        (1 / 2 : ENNReal) • Measure.dirac 1
     let Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun u =>
       Matrix.of fun i j =>
         if i = j then 2
         else if u = 0 ∧ s(i, j) = s(0, 1) then 1
         else if u = 1 ∧ s(i, j) = s(0, 2) then 1
         else 0
     (∀ u, (Y u).PosDef) ∧
     (∫ u, dF (Y u) (Sd 3 1) ^ 2 ∂μ = 0) ∧
     sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ 3 1) = 1) ∧
    /- (14) Proposition 4.10 (`prop:psd`) and diagonal-shift remark -/
    (∀ (p d : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
      (∀ E : Finset (Sym2 (Fin p)),
        dF Y (Omega E) ≤ dF Y (Omega E ∩ {S | S.PosSemidef}) ∧
        dF Y (Omega E ∩ {S | S.PosSemidef}) ≤
          Real.sqrt (dF Y (Omega E) ^ 2 + (p : ℝ) * ζPos (proj Y E) ^ 2) ∧
        ∀ Λ : Fin p → ℝ, (proj Y E + Matrix.diagonal Λ).PosSemidef →
          dF Y (Omega E ∩ {S | S.PosSemidef}) ^ 2 ≤ dF Y (Omega E) ^ 2 + ∑ i, Λ i ^ 2) ∧
      dF Y (Sd p d) ≤ dF Y (Sd p d ∩ {S | S.PosSemidef}) ∧
      dF Y (Sd p d ∩ {S | S.PosSemidef}) ≤
        sInf ((fun E => Real.sqrt (dF Y (Omega E) ^ 2 + (p : ℝ) * ζPos (proj Y E) ^ 2)) ''
          B p d)) ∧
    /- (15) Proposition 5.1 (`prop:block`), Corollary 5.3 (`cor:local` (i)), Example 5.2 (`ex:block`) -/
    (∀ (p K d r : ℕ) (part : Fin p → Fin K) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
      0 ≤ blockBoundSq d r part Y ∧
      blockBoundSq d r part Y ≤ dF Y (explainSet p d r) ^ 2) ∧
    (∀ (p d r : ℕ) (V : Finset (Fin p)) (e : Fin V.card ≃ V)
      (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
      dF (Y.submatrix (fun i => (e i).1) (fun j => (e j).1)) (explainSet V.card d r) ≤
        dF Y (explainSet p d r)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      let Y := (1 : Matrix (Fin 24) (Fin 24) ℝ) + exBlockL θ
      θ / Real.sqrt 2 ≤ dF Y (explainSet 24 1 2) ∧
      dF Y (explainSet 24 1 2) ≤ θ ∧
      (exBlockL θ).PosSemidef ∧
      (exBlockL θ).trace = 3 + θ ∧
      (exBlockL θ).trace < 4 ∧
      ∀ x : Fin 24 → ℝ, dotProduct x ((exBlockL θ).mulVec x) ≤ 2 * dotProduct x x) := by
  sorry

end OMA.S_arxiv_2611_19322_c2
