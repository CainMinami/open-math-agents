-- corrects: arxiv-2610.04944
import Mathlib

/-!
# Near-optimal minimax complexity: chain, dual-path, search, exposure-cap, and boundary theorems

Source: https://arxiv.org/abs/2610.04944 (Qihao Zhou, *Near-Optimal Complexity of Finite-Sum
Nonconvex-Strongly-Concave Minimax Optimization*, `main.tex`, Sections 2–4 and Appendices A–D).

Parent issue: `statements/arxiv-2610.04944.lean` (PR `#140420` by `@unbowedgod`; proof PR
`#204210` by `@shingokmg`, flagged `2026-12-13`) formalizes only the auxiliary scalar potential
estimates of Appendix A.1 (`potential 1 = 0`, `potential 0 ≤ 10`, first two derivatives, and
`|potential''| ≤ 360`), omitting the primal chain, dual-path elimination and endpoint estimates,
global averaged smoothness and strong concavity of the hard-instance family, adaptive search
moments, the dual-path exposure-cost cap, and the `κ = 1` boundary reduction.

What is stated here (preserving parent `potential` and its theorem verbatim):
1. Parent statement verbatim (Appendix A.1, `eq:gamma`): `potential 1 = 0`, `potential 0 ≤ 10`,
   `deriv potential 0 = 0`, `deriv potential 1 = 0`, `0 ≤ potential t`, both derivatives, and
   `|deriv (deriv potential) t| ≤ 360`.
2. Primal chain `baseChain d` (`eq:basechain`, `eq:base`): nonnegativity, zero minimum at `1`,
   initial gap `≤ 1/2 + 10 * d`, exact directional derivative certifying `baseChainGrad d`,
   global gradient Lipschitz bound `365`, and the unexposed-endpoint lower bound
   `x_{d-1} = x_d = 0 → ‖∇baseChain d x‖ > 1/4` (CDHS Lemma 3, proved directly here).
3. Dual-path elimination and endpoint estimates (`eq:bridge`, `lem:endpoint`): for `m ≥ 2`, `μ > 0`,
   `w > 0`, `H = μ I + w P_m` has a positive inverse column `u = H⁻¹ e_m`, exact Schur-complement
   maximization `eq:bridge`, and for `n ≥ 2`, `L > 0`, `μ > 0`, `κ = L / μ ≥ 2`,
   `1 ≤ ρ`, `ϑ * (ρ - 1) ≤ 16`, `ϑ * b⁻¹ ≤ 9 * L`, and `m - 1 ≥ (1 / 12) * √(κ / √n)`.
4. Matching identity, componentwise strong concavity, exact elimination `Φ(x) = h * baseChain d x`,
   and global averaged `L`-smoothness (`app:smooth`, `eq:matching`, `eq:gBbounds`,
   `eq:secondmoment`, `eq:dualms`) for every valid edge-owner assignment `σ`.
5. Adaptive search moments and Paley–Zygmund lower tail (`lem:search`, `eq:searchmoments`):
   for `S = ∑_{q < J} R_q` with independent uniform ranks on `{1, …, n}` (block start) and
   `{1, …, n - 1}` (interior), `E[S] ≥ n J / 2`, `E[S²] ≤ (4 / 3) (E[S])²`, and
   `P(S > n J / 8) ≥ 27 / 64`.
6. Exposure cost cap for weighted dual paths (`prop:iscap`, `eq:isweightedresistance`, `eq:iscap`):
   strict monotonicity of `u = H⁻¹ e_1`, `ρ - 1 ≥ (n / κ) ∑ (m - 1 - k) / r_k ≥ (n / κ) max(S, S² / 2)`,
   and `h * n * S ≤ L * min(κ, √(2 n κ))` under `h ≤ L` and `h (ρ - 1) ≤ L`.
7. Boundary case `κ = 1` (`prop:boundary`, `eq:boundaryreduction`, `eq:boundaryvariance`):
   exact reduction `f(x, y) = f(x, 0) - (L / 2) ‖y‖²`, `Φ(x) = f(x, 0)`, and `L`-smoothness of
   `x ↦ ∇_x f(x, 0)` on arbitrary real inner product spaces (Euclidean joint norm), plus the
   recursive variance-reduction descent and fixed-budget bound.

Not covered: the full algorithmic oracle-model lower/upper bounds of `thm:matching`, `thm:as`,
`thm:smallupper`, `thm:is`, `prop:upper`, and `prop:iscomparison` (including the cited Catalyst
and JST solvers and the stochastic coupling formalization of zero-respecting IFO algorithms); and
the intermediate-condition-number gap for individual smoothness left open in the paper.

Credit: @unbowedgod, @yhay81
-/

namespace OMA.S_arxiv_2610_04944_c2

open scoped BigOperators

/-- Parent scalar potential `Γ(t) = 120 ∫₁ᵗ u² (u - 1) / (1 + u²) du`. -/
noncomputable def potential (t : ℝ) : ℝ :=
  120 * ∫ u : ℝ in 1..t, u ^ 2 * (u - 1) / (1 + u ^ 2)

/-- First derivative formula `Γ'(t) = 120 t² (t - 1) / (1 + t²)`. -/
noncomputable def potentialDeriv (t : ℝ) : ℝ :=
  120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))

/-- Base nonconvex primal chain `F_d(x)` from `eq:basechain` (`x : Fin (d + 1) → ℝ`). -/
noncomputable def baseChain (d : ℕ) (x : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x 0 - 1) ^ 2 +
    (1 / 2 : ℝ) * ∑ j : Fin d, (x j.castSucc - x j.succ) ^ 2 +
    ∑ j : Fin d, potential (x j.castSucc)

/-- Explicit gradient `∇F_d(x)` of `baseChain d`. -/
noncomputable def baseChainGrad (d : ℕ) (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  (if i.val = 0 then x i - 1 else 0) +
    (if h : 0 < i.val then x i - x ⟨i.val - 1, by omega⟩ else 0) +
    (if h : i.val < d then x i - x ⟨i.val + 1, by omega⟩ else 0) +
    (if i.val < d then potentialDeriv (x i) else 0)

/-- Weighted path Laplacian `∑_{k < m - 1} w_k (e_k - e_{k+1})(e_k - e_{k+1})ᵀ`. -/
noncomputable def weightedPathLap (m : ℕ) (w : Fin (m - 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ k : Fin (m - 1), Matrix.of fun i j =>
    w k * (if i.val = k.val then (1 : ℝ) else if i.val = k.val + 1 then -1 else 0) *
      (if j.val = k.val then (1 : ℝ) else if j.val = k.val + 1 then -1 else 0)

/-- Unweighted path Laplacian `P_m` (`eq:dualpath`). -/
noncomputable def pathLap (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  weightedPathLap m (fun _ => 1)

/-- Dual-path matrix `H = μ I + w P_m` (`eq:dualpath`). -/
noncomputable def dualHess (m : ℕ) (μ w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  μ • (1 : Matrix (Fin m) (Fin m) ℝ) + w • pathLap m

/-- Component edge-incidence Laplacian `P_i` on block `Fin m` for an owner assignment. -/
noncomputable def ownerLap (m n : ℕ) (owner : Fin (m - 1) → Fin n) (i : Fin n) :
    Matrix (Fin m) (Fin m) ℝ :=
  weightedPathLap m (fun k => if owner k = i then 1 else 0)

/-- Validity of a block edge-owner assignment: consecutive edges have distinct owners. -/
def validOwner (m n : ℕ) (owner : Fin (m - 1) → Fin n) : Prop :=
  ∀ k : Fin (m - 1), ∀ h : k.val + 1 < m - 1, owner ⟨k.val + 1, h⟩ ≠ owner k

/-- Exact Euclidean squared norm of a product vector `(u, v)`. -/
noncomputable def sqNormProd (d m : ℕ) (x : Fin (d + 1) → ℝ) (y : Fin d → Fin m → ℝ) : ℝ :=
  (∑ j : Fin (d + 1), (x j) ^ 2) + ∑ j : Fin d, ∑ r : Fin m, (y j r) ^ 2

/-- Separable primal term `g(x)` from `eq:g`. -/
noncomputable def primalG (d : ℕ) (h ρ : ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  h * ((1 / 2 : ℝ) * (x 0 - 1) ^ 2 + ∑ j : Fin d, potential (x j.castSucc)) -
    h * (ρ - 1) / 2 * ∑ j : Fin d, ((x j.castSucc) ^ 2 + (x j.succ) ^ 2)

/-- Gradient of `primalG d h ρ`. -/
noncomputable def primalGGrad (d : ℕ) (h ρ : ℝ) (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  h * ((if i.val = 0 then x i - 1 else 0) + (if i.val < d then potentialDeriv (x i) else 0)) -
    h * (ρ - 1) * ((if i.val < d then x i else 0) + (if 0 < i.val then x i else 0))

/-- Coupling map `B x` from `eq:B`. -/
noncomputable def couplingB (d m : ℕ) (c : ℝ) (x : Fin (d + 1) → ℝ) : Fin d → Fin m → ℝ :=
  fun j r =>
    (if r.val = 0 then c * x j.castSucc else 0) -
    (if r.val = m - 1 then c * x j.succ else 0)

/-- Adjoint coupling map `Bᵀ y` from `eq:B`. -/
noncomputable def couplingBT (d m : ℕ) (c : ℝ) (y : Fin d → Fin m → ℝ) : Fin (d + 1) → ℝ :=
  fun i =>
    (if h : i.val < d ∧ 0 < m then c * y ⟨i.val, h.1⟩ ⟨0, h.2⟩ else 0) -
    (if h : 0 < i.val ∧ 0 < m then c * y ⟨i.val - 1, by omega⟩ ⟨m - 1, by omega⟩ else 0)

/-- Dual-block linear operator `K_i y` from `eq:instance`. -/
noncomputable def dualKi (d m n : ℕ) (μ w : ℝ) (σ : Fin d → Fin (m - 1) → Fin n) (i : Fin n)
    (y : Fin d → Fin m → ℝ) : Fin d → Fin m → ℝ :=
  fun j => (μ • (1 : Matrix (Fin m) (Fin m) ℝ) + ((n : ℝ) * w) • ownerLap m n (σ j) i).mulVec (y j)

/-- Exact finite-product domain for the independent ranks `R_q` of `lem:search`. -/
abbrev SearchSpace (n d m : ℕ) : Type :=
  ∀ q : Fin ((d - 1) * (m - 1)), Fin (if q.val % (m - 1) = 0 then n else n - 1)

/-- Uniform probability weight on `SearchSpace n d m`. -/
noncomputable def searchWeight (n d m : ℕ) : ℝ :=
  ∏ q : Fin ((d - 1) * (m - 1)), ((if q.val % (m - 1) = 0 then n else n - 1 : ℕ) : ℝ)⁻¹

/-- Total adaptive search rank sum `S = ∑_q R_q` (`R_q ∈ {1, …, N_q}`). -/
noncomputable def searchSum (n d m : ℕ) (r : SearchSpace n d m) : ℝ :=
  ∑ q : Fin ((d - 1) * (m - 1)), ((r q).val + 1 : ℝ)

theorem main :
    /- (1) Parent statement verbatim (Appendix A.1, `eq:gamma`) -/
    (potential 1 = 0 ∧ potential 0 ≤ 10 ∧ deriv potential 0 = 0 ∧ deriv potential 1 = 0 ∧
      ∀ t : ℝ, 0 ≤ potential t ∧
        HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t ∧
        HasDerivAt (deriv potential)
          (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t ∧
        |deriv (deriv potential) t| ≤ 360) ∧
    /- (2) Primal base chain `F_d` (`eq:basechain`, `eq:base`, `Lip(∇F_d) ≤ 365`) -/
    (∀ (d : ℕ), 1 ≤ d →
      (∀ x : Fin (d + 1) → ℝ, 0 ≤ baseChain d x) ∧
      baseChain d (fun _ => 1) = 0 ∧
      baseChain d (fun _ => 0) ≤ (1 / 2 : ℝ) + 10 * d ∧
      (∀ x h : Fin (d + 1) → ℝ,
        HasDerivAt (fun t : ℝ => baseChain d (fun i => x i + t * h i))
          (∑ i : Fin (d + 1), baseChainGrad d x i * h i) 0) ∧
      (∀ x y : Fin (d + 1) → ℝ,
        ∑ i : Fin (d + 1), (baseChainGrad d x i - baseChainGrad d y i) ^ 2 ≤
          365 ^ 2 * ∑ i : Fin (d + 1), (x i - y i) ^ 2) ∧
      (∀ x : Fin (d + 1) → ℝ,
        x ⟨d - 1, by omega⟩ = 0 → x ⟨d, by omega⟩ = 0 →
        (1 / 4 : ℝ) ^ 2 < ∑ i : Fin (d + 1), (baseChainGrad d x i) ^ 2)) ∧
    /- (3) Dual-path elimination (`eq:bridge`) and endpoint estimates (`lem:endpoint`) -/
    (∀ (m : ℕ) (hm : 2 ≤ m) (μ w : ℝ), 0 < μ → 0 < w →
      let H := dualHess m μ w
      ∃ u : Fin m → ℝ,
        H.mulVec u = Pi.single ⟨m - 1, by omega⟩ 1 ∧
        (∀ i : Fin m, 0 < u i) ∧
        let b := u ⟨0, by omega⟩
        let a := u ⟨m - 1, by omega⟩
        let ρ := a / b
        1 ≤ ρ ∧
        (∀ h u0 v0 : ℝ, 0 ≤ h →
          let c := Real.sqrt (h / b)
          let yStar : Fin m → ℝ := fun i => c * (u0 * u ⟨m - 1 - i.val, by omega⟩ - v0 * u i)
          (∀ y : Fin m → ℝ,
            c * (u0 * y ⟨0, by omega⟩ - v0 * y ⟨m - 1, by omega⟩) -
              (1 / 2 : ℝ) * dotProduct y (H.mulVec y) ≤
            (h / 2) * (u0 - v0) ^ 2 + (h * (ρ - 1) / 2) * (u0 ^ 2 + v0 ^ 2)) ∧
          c * (u0 * yStar ⟨0, by omega⟩ - v0 * yStar ⟨m - 1, by omega⟩) -
            (1 / 2 : ℝ) * dotProduct yStar (H.mulVec yStar) =
          (h / 2) * (u0 - v0) ^ 2 + (h * (ρ - 1) / 2) * (u0 ^ 2 + v0 ^ 2)) ∧
        (∀ (n : ℕ) (L : ℝ), 2 ≤ n → 0 < L → 2 ≤ L / μ →
          w = L / (16 * Real.sqrt n) →
          m = max 2 ⌊Real.sqrt (w / μ)⌋₊ →
          let κ := L / μ
          let ϑ := min 1 (κ / Real.sqrt n)
          ϑ * (ρ - 1) ≤ 16 ∧ ϑ * b⁻¹ ≤ 9 * L ∧
          (1 / 12 : ℝ) * Real.sqrt (κ / Real.sqrt n) ≤ (m - 1 : ℝ))) ∧
    /- (4) Matching identity, strong concavity, averaged `L`-smoothness, and elimination -/
    (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (owner : Fin (m - 1) → Fin n),
      validOwner m n owner →
      (∀ i : Fin n,
        ownerLap m n owner i * ownerLap m n owner i = (2 : ℝ) • ownerLap m n owner i) ∧
      (∀ (i : Fin n) (v : Fin m → ℝ),
        0 ≤ dotProduct v ((ownerLap m n owner i).mulVec v) ∧
        dotProduct v ((ownerLap m n owner i).mulVec v) ≤ 2 * dotProduct v v) ∧
      (∀ v : Fin m → ℝ,
        dotProduct ((pathLap m).mulVec v) ((pathLap m).mulVec v) ≤ 16 * dotProduct v v)) ∧
    (∀ (n d m : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hd : 1 ≤ d) (L μ : ℝ),
      0 < L → 0 < μ → 2 ≤ L / μ →
      let w := L / (16 * Real.sqrt n)
      m = max 2 ⌊Real.sqrt (w / μ)⌋₊ →
      let κ := L / μ
      let ϑ := min 1 (κ / Real.sqrt n)
      let h := (L / 2000) * ϑ
      let H := dualHess m μ w
      ∀ (σ : Fin d → Fin (m - 1) → Fin n), (∀ j, validOwner m n (σ j)) →
      ∃ (u : Fin m → ℝ),
        H.mulVec u = Pi.single ⟨m - 1, by omega⟩ 1 ∧
        let b := u ⟨0, by omega⟩
        let ρ := u ⟨m - 1, by omega⟩ / b
        let c := Real.sqrt (h / b)
        /- Exact elimination `Φ(x) = h * baseChain d x` -/
        (∀ (x : Fin (d + 1) → ℝ) (y : Fin d → Fin m → ℝ),
          primalG d h ρ x +
            (∑ j : Fin d, ∑ r : Fin m, couplingB d m c x j r * y j r) -
            (1 / 2 : ℝ) * ∑ j : Fin d, dotProduct (y j) (H.mulVec (y j)) ≤
          h * baseChain d x) ∧
        (∀ x : Fin (d + 1) → ℝ,
          let yStar : Fin d → Fin m → ℝ := fun j r =>
            c * (x j.castSucc * u ⟨m - 1 - r.val, by omega⟩ - x j.succ * u r)
          primalG d h ρ x +
            (∑ j : Fin d, ∑ r : Fin m, couplingB d m c x j r * yStar j r) -
            (1 / 2 : ℝ) * ∑ j : Fin d, dotProduct (yStar j) (H.mulVec (yStar j)) =
          h * baseChain d x) ∧
        /- Componentwise `μ`-strong concavity -/
        (∀ (i : Fin n) (y : Fin d → Fin m → ℝ),
          μ * ∑ j : Fin d, dotProduct (y j) (y j) ≤
            ∑ j : Fin d, dotProduct (y j) (dualKi d m n μ w σ i y j)) ∧
        /- Global averaged `L`-smoothness (eq:gBbounds, eq:secondmoment, eq:dualms) -/
        (∀ (x x' : Fin (d + 1) → ℝ) (y y' : Fin d → Fin m → ℝ),
          ((1 : ℝ) / n) * ∑ i : Fin n,
            sqNormProd d m
              (fun j => (primalGGrad d h ρ x j - primalGGrad d h ρ x' j) +
                (couplingBT d m c (fun j' r => y j' r - y' j' r) j))
              (fun j r => couplingB d m c (fun j' => x j' - x' j') j r -
                dualKi d m n μ w σ i (fun j' r' => y j' r' - y' j' r') j r) ≤
          L ^ 2 * sqNormProd d m (fun j => x j - x' j) (fun j r => y j r - y' j r))) ∧
    /- (5) Adaptive search moments and Paley–Zygmund lower tail (`lem:search`, `eq:searchmoments`) -/
    (∀ (n d m : ℕ), 2 ≤ n → 2 ≤ d → 2 ≤ m →
      let J : ℝ := ((d - 1) * (m - 1) : ℕ)
      let μS : ℝ := ∑ r : SearchSpace n d m, searchWeight n d m * searchSum n d m r
      let m2S : ℝ := ∑ r : SearchSpace n d m, searchWeight n d m * (searchSum n d m r) ^ 2
      let tail : ℝ := ∑ r : SearchSpace n d m,
        if (n : ℝ) * J / 8 < searchSum n d m r then searchWeight n d m else 0
      (n : ℝ) * J / 2 ≤ μS ∧ m2S ≤ (4 / 3 : ℝ) * μS ^ 2 ∧ (27 / 64 : ℝ) ≤ tail) ∧
    /- (6) Exposure cost cap for weighted dual paths (`prop:iscap`) -/
    (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (μ L h : ℝ)
      (w r : Fin (m - 1) → ℝ),
      0 < μ → μ ≤ L → 0 ≤ h → h ≤ L →
      (∀ k, 0 < w k) → (∀ k, 1 ≤ r k) → (∀ k, r k ≤ (n : ℝ)) →
      (∀ k, w k ≤ r k * L / (n : ℝ)) →
      let H := μ • (1 : Matrix (Fin m) (Fin m) ℝ) + weightedPathLap m w
      let S := ∑ k : Fin (m - 1), (r k)⁻¹
      let κ := L / μ
      ∃ u : Fin m → ℝ,
        H.mulVec u = Pi.single ⟨0, by omega⟩ 1 ∧
        (∀ i j : Fin m, i < j → u j < u i) ∧
        (∀ i : Fin m, 0 < u i) ∧
        let ρ := u ⟨0, by omega⟩ / u ⟨m - 1, by omega⟩
        (n : ℝ) / κ * ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k ≤ ρ - 1 ∧
        max S (S ^ 2 / 2) ≤ ∑ k : Fin (m - 1), ((m - 1 - k.val : ℕ) : ℝ) / r k ∧
        (h * (ρ - 1) ≤ L → h * ((n : ℝ) * S) ≤ L * min κ (Real.sqrt (2 * (n : ℝ) * κ)))) ∧
    /- (7) Boundary case `κ = 1` (`prop:boundary`, `eq:boundaryreduction`, `eq:boundaryvariance`) -/
    ((∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (f : E × F → ℝ) (gx : E → F → E) (gy : E → F → F) (L : ℝ),
        0 < L →
        (∀ x y h, HasDerivAt (fun t : ℝ => f (x + t • h, y)) (inner ℝ (gx x y) h) 0) →
        (∀ x y k, HasDerivAt (fun t : ℝ => f (x, y + t • k)) (inner ℝ (gy x y) k) 0) →
        (∀ x y x' y',
          ‖gx x y - gx x' y'‖ ^ 2 + ‖gy x y - gy x' y'‖ ^ 2 ≤
            L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) →
        (∀ x y y',
          L * ‖y - y'‖ ^ 2 ≤ -inner ℝ (gy x y - gy x y') (y - y')) →
        gy 0 0 = 0 →
        (∀ x y y', gy x y - gy x y' = -L • (y - y') ∧ gx x y = gx x y') ∧
        (∀ x y, f (x, y) = f (x, 0) - (L / 2) * ‖y‖ ^ 2) ∧
        (∀ x, IsGreatest (Set.range fun y : F => f (x, y)) (f (x, 0))) ∧
        (∀ x x', ‖gx x 0 - gx x' 0‖ ≤ L * ‖x - x'‖)) ∧
     (∀ (n : ℕ) (L Δ ε : ℝ) (T : ℕ)
        (Gseq gnorm2 vnorm2 enorm2 : ℕ → ℝ),
        1 ≤ n → 0 < L → 0 < Δ → 0 < ε →
        let q : ℕ := ⌈Real.sqrt n⌉₊
        let η : ℝ := 1 / (4 * L)
        T = max 1 ⌈8 * L * Δ / ε ^ 2⌉₊ →
        (∀ t, t < T → Gseq (t + 1) ≤ Gseq t - (η / 2) * gnorm2 t -
          (η / 2) * (1 - L * η) * vnorm2 t + (η / 2) * enorm2 t) →
        (∀ t, t < T → 0 ≤ vnorm2 t) →
        Gseq 0 - Gseq T ≤ Δ →
        (∑ t ∈ Finset.range T, enorm2 t) ≤ (1 / 16 : ℝ) * ∑ t ∈ Finset.range T, vnorm2 t →
        (∑ t ∈ Finset.range T, gnorm2 t) / (T : ℝ) ≤ ε ^ 2 ∧
        n * ((T + q - 1) / q) + 2 * q * T ≤
          n + 3 * q * T)) := by
  sorry

end OMA.S_arxiv_2610_04944_c2
