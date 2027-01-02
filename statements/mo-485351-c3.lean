-- corrects: mo-485351-c2
import Mathlib

/-!
Canonical (maximum-entropy) ensemble for weighted bipartite networks preserving expected node
degrees and expected node strengths (MathOverflow 485351,
https://mathoverflow.net/questions/485351), in the framework of Squartini et al. (Bipartite
Enhanced Configuration Model, BiECM).

Building on the independent Bernoulli-geometric edge-mass and network-sampling setup of
`mo-485351-c2`, this edition supplies the missing mathematical content:
1. Direct node-level degree and strength expectation constraints on probability laws.
2. Exact characterization of forced boundary edges (absent, present, unit-weight) and the
   node-level Lagrange-multiplier parameterization `(α, β)` of edge parameters `(p, r)` and the
   exact Gibbs exponential-family form on the feasible support.
3. The `2(m + n)` coupled maximum-likelihood / saddle-point equations determining the node
   multipliers from observed degrees and strengths, together with the open convex dual domain,
   concavity of the dual log-likelihood, and exact partial-derivative formulas matching the
   degree and strength residuals.
4. Strong duality, uniqueness of the maximum-entropy distribution, and equivalence between
   solving the coupled equations, maximizing the concave dual log-likelihood, and generating the
   unique maximum-entropy ensemble.
5. In the strictly interior regime (no forced boundary edges), explicit positive node fitnesses
   `(x, y, u, v)` yielding the standard BiECM formulas
   `r_{ij} = y_i v_j` and `p_{ij} = x_i u_j y_i v_j / (1 - y_i v_j + x_i u_j y_i v_j)`
   and the coupled Squartini et al. degree-and-strength equations.
-/

namespace OMA.S_mo_485351_c3

open scoped Classical

noncomputable section

abbrev Edge (m n : ℕ) := Fin m × Fin n
abbrev Network (m n : ℕ) := Edge m n → ℕ
abbrev Moments (m n : ℕ) := Edge m n → ℝ × ℝ
abbrev Node (m n : ℕ) := Fin m ⊕ Fin n

variable {m n : ℕ}

/-- Binary link indicator: `0` for weight `0`, `1` for positive weight. -/
def link (k : ℕ) : ℝ := if k = 0 then 0 else 1

/-- Set of edges incident to vertex `v`. -/
def star (v : Node m n) : Finset (Edge m n) :=
  match v with
  | .inl i => Finset.univ.filter fun e => e.1 = i
  | .inr j => Finset.univ.filter fun e => e.2 = j

/-- Degree of vertex `v` in network `w`. -/
def degree (w : Network m n) (v : Node m n) : ℝ :=
  ∑ e ∈ star v, link (w e)

/-- Strength (sum of incident edge weights) of vertex `v` in network `w`. -/
def strength (w : Network m n) (v : Node m n) : ℝ :=
  ∑ e ∈ star v, (w e : ℝ)

/-- Excess strength `strength - degree` of vertex `v` in network `w`. -/
def excessStrength (w : Network m n) (v : Node m n) : ℝ :=
  strength w v - degree w v

/-- Edge-level marginal equations: `(x e).1` is expected presence and `(x e).2` is expected
excess weight, so `(x e).1 + (x e).2` is expected weight. -/
def margins (w : Network m n) (x : Moments m n) : Prop :=
  ∀ v : Node m n,
    (∑ e ∈ star v, (x e).1) = degree w v ∧
    (∑ e ∈ star v, ((x e).1 + (x e).2)) = strength w v

/-- Single-edge moment feasibility: `p ∈ [0, 1]`, `t ≥ 0`, and `p = 0 → t = 0`. -/
def goodMoment (p t : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t ∧ (p = 0 → t = 0)

/-- Feasible edge moment matrices for the degree and strength sequences of `w`. -/
def feasibleMoment (w : Network m n) (x : Moments m n) : Prop :=
  margins w x ∧ ∀ e, goodMoment (x e).1 (x e).2

/-- A probability mass function on `Network m n`. -/
def law (P : Network m n → ℝ) : Prop :=
  (∀ g, 0 ≤ P g) ∧ HasSum P 1

/-- Expected degree and strength constraints matching `w` at every node. -/
def matchesConstraints (w : Network m n) (P : Network m n → ℝ) : Prop :=
  ∀ v : Node m n,
    HasSum (fun g => P g * degree g v) (degree w v) ∧
    HasSum (fun g => P g * strength g v) (strength w v)

/-- Single-edge Bernoulli-geometric distribution: `0` with probability `1 - p`,
and `k + 1` with probability `p * (1 - r) * r ^ k`. -/
def edgeMass (p r : ℝ) : ℕ → ℝ
  | 0 => 1 - p
  | k + 1 => p * (1 - r) * r ^ k

/-- Independent edge-product distribution on `Network m n`. -/
def sample (p r : Edge m n → ℝ) (g : Network m n) : ℝ :=
  ∏ e, edgeMass (p e) (r e) (g e)

/-- Edge `e` is forced absent if every feasible moment matrix gives it presence probability `0`. -/
def forcedAbsent (w : Network m n) (e : Edge m n) : Prop :=
  ∀ x, feasibleMoment w x → (x e).1 = 0

/-- Edge `e` is forced present if every feasible moment matrix gives it presence probability `1`. -/
def forcedPresent (w : Network m n) (e : Edge m n) : Prop :=
  ∀ x, feasibleMoment w x → (x e).1 = 1

/-- Edge `e` is forced to unit-or-zero weight if every feasible moment matrix has zero excess weight. -/
def forcedUnit (w : Network m n) (e : Edge m n) : Prop :=
  ∀ x, feasibleMoment w x → (x e).2 = 0

/-- Networks compatible with the forced boundary edges of `w`. -/
def validSupport (w : Network m n) (g : Network m n) : Prop :=
  (∀ e, forcedAbsent w e → g e = 0) ∧
  (∀ e, forcedPresent w e → 1 ≤ g e) ∧
  (∀ e, forcedUnit w e → g e ≤ 1)

/-- Strictly interior regime: there exists a feasible moment matrix with all `p_e ∈ (0, 1)` and `t_e > 0`. -/
def strictlyInterior (w : Network m n) : Prop :=
  ∃ x : Moments m n, margins w x ∧ ∀ e, (x e).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < (x e).2

/-- Open convex domain of node-level Lagrange multipliers `(α, β)` ensuring geometric convergence. -/
def dualDom (w : Network m n) : Set ((Node m n → ℝ) × (Node m n → ℝ)) :=
  {θ | ∀ e : Edge m n, ¬ forcedUnit w e → 0 < θ.2 (.inl e.1) + θ.2 (.inr e.2)}

/-- Geometric parameter `r_e` induced by node excess-weight multipliers `β`. -/
def rParam (w : Network m n) (β : Node m n → ℝ) (e : Edge m n) : ℝ :=
  if forcedUnit w e then 0 else Real.exp (-(β (.inl e.1) + β (.inr e.2)))

/-- Bernoulli presence probability `p_e` induced by node multipliers `(α, β)`. -/
def pParam (w : Network m n) (α β : Node m n → ℝ) (e : Edge m n) : ℝ :=
  let a := Real.exp (-(α (.inl e.1) + α (.inr e.2)))
  let r := rParam w β e
  if forcedAbsent w e then 0
  else if forcedPresent w e then 1
  else a / (1 - r + a)

/-- Edge-level partition function on `validSupport w`. -/
def edgeZ (w : Network m n) (α β : Node m n → ℝ) (e : Edge m n) : ℝ :=
  let a := Real.exp (-(α (.inl e.1) + α (.inr e.2)))
  let r := rParam w β e
  if forcedAbsent w e then 1
  else if forcedPresent w e then a / (1 - r)
  else 1 + a / (1 - r)

/-- Dual log-likelihood (log-probability of `w` under the node-multiplier Gibbs ensemble). -/
def dualLogLik (w : Network m n) (θ : (Node m n → ℝ) × (Node m n → ℝ)) : ℝ :=
  -(∑ v, (θ.1 v * degree w v + θ.2 v * excessStrength w v)) -
    ∑ e, Real.log (edgeZ w θ.1 θ.2 e)

/-- The `2(m + n)` coupled maximum-likelihood / saddle-point equations determining `(α, β)`
from the observed degrees and strengths of `w`. -/
def saddlePoint (w : Network m n) (α β : Node m n → ℝ) : Prop :=
  ∀ v : Node m n,
    (∑ e ∈ star v, pParam w α β e) = degree w v ∧
    (∑ e ∈ star v, pParam w α β e / (1 - rParam w β e)) = strength w v

theorem main : ∀ (m n : ℕ) (w : Network m n),
    IsOpen (dualDom w) ∧
    Convex ℝ (dualDom w) ∧
    ConcaveOn ℝ (dualDom w) (dualLogLik w) ∧
    (∀ θ ∈ dualDom w, ∀ v : Node m n,
      HasDerivAt (fun t => dualLogLik w (Function.update θ.1 v t, θ.2))
        ((∑ e ∈ star v, pParam w θ.1 θ.2 e) - degree w v) (θ.1 v) ∧
      HasDerivAt (fun t => dualLogLik w (θ.1, Function.update θ.2 v t))
        ((∑ e ∈ star v, pParam w θ.1 θ.2 e * rParam w θ.2 e / (1 - rParam w θ.2 e)) -
          excessStrength w v) (θ.2 v)) ∧
    ∃ (α β : Node m n → ℝ),
      (α, β) ∈ dualDom w ∧
      saddlePoint w α β ∧
      let P := sample (pParam w α β) (rParam w β)
      let H := -dualLogLik w (α, β)
      (∀ e, pParam w α β e ∈ Set.Icc (0 : ℝ) 1 ∧ rParam w β e ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ g, P g = if validSupport w g then
          Real.exp (-(∑ v, (α v * degree g v + β v * excessStrength g v))) /
            ∏ e, edgeZ w α β e
        else 0) ∧
      law P ∧
      matchesConstraints w P ∧
      HasSum (fun g => Real.negMulLog (P g)) H ∧
      (∀ Q : Network m n → ℝ, law Q → matchesConstraints w Q →
        ∃ K : ℝ, HasSum (fun g => Real.negMulLog (Q g)) K ∧
          K ≤ H ∧ (K = H ↔ Q = P) ∧
          ∀ θ ∈ dualDom w, K ≤ -dualLogLik w θ) ∧
      (∀ θ ∈ dualDom w,
        (saddlePoint w θ.1 θ.2 ↔ IsMaxOn (dualLogLik w) (dualDom w) θ) ∧
        (saddlePoint w θ.1 θ.2 ↔ sample (pParam w θ.1 θ.2) (rParam w θ.2) = P)) ∧
      (strictlyInterior w →
        ∃ (x y : Fin m → ℝ) (u v : Fin n → ℝ),
          (∀ i, 0 < x i ∧ 0 < y i) ∧
          (∀ j, 0 < u j ∧ 0 < v j) ∧
          (∀ i j, y i * v j < 1) ∧
          (∀ i j,
            rParam w β (i, j) = y i * v j ∧
            pParam w α β (i, j) =
              (x i * u j * y i * v j) / (1 - y i * v j + x i * u j * y i * v j)) ∧
          (∀ i,
            (∑ j, (x i * u j * y i * v j) / (1 - y i * v j + x i * u j * y i * v j)) =
              degree w (.inl i) ∧
            (∑ j, (x i * u j * y i * v j) /
                ((1 - y i * v j) * (1 - y i * v j + x i * u j * y i * v j))) =
              strength w (.inl i)) ∧
          (∀ j,
            (∑ i, (x i * u j * y i * v j) / (1 - y i * v j + x i * u j * y i * v j)) =
              degree w (.inr j) ∧
            (∑ i, (x i * u j * y i * v j) /
                ((1 - y i * v j) * (1 - y i * v j + x i * u j * y i * v j))) =
              strength w (.inr j))) := by
  sorry

end

end OMA.S_mo_485351_c3
