-- corrects: arxiv-1911.03687
import Mathlib

/-!
Lyapunov Function Partial Different Equations for Stability Analysis of a Class of Chemical Reaction Networks,
https://arxiv.org/abs/1911.03687
Question: "the conjecture that Lyapunov function PDEs approach can serve for any MAS" (mass action system): for a system
with a stable positive equilibrium, the Lyapunov function PDE of the network has a solution f that is a Lyapunov
function for that equilibrium (Fang and Gao, arXiv:1510.04044, Section 7).

Partial answer: `main` proves this for every one-species mass action network in which all reactions change the number of
molecules by +m or -m for one fixed m ≥ 1 (arbitrary inputs, rates and number of reactions), at every
asymptotically stable positive equilibrium a. The solution f is C^2 on (0,∞), solves the PDE
∑ k_i x^(in_i) (1 - exp((out_i - in_i) f'(x))) = 0, satisfies f(a) = 0, and near a has f > 0 and f' * field < 0 off a.
It also satisfies the boundary condition at 0 for the boundary complex set {0}, whenever some reaction has output 0 or
none has input 0 (otherwise this condition asks a positive constant to tend to 0, and no f satisfies it). Networks
with several species or unequal jumps are not treated. Networks with a one-dimensional stoichiometric subspace are
studied in the work of Fang and Gao, so this case should be regarded as known in substance.

The parent assumed only Lyapunov stability but asked for attraction, and was refuted by a network with zero field.
Here the hypothesis is asymptotic stability, as intended.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1911_03687_c2

open Filter Topology

/-- A one-species network with `r` reactions `input i • X → output i • X`. -/
structure Network (r : ℕ) where
  input : Fin r → ℕ
  output : Fin r → ℕ
  rate : Fin r → ℝ
  rate_pos : ∀ i, 0 < rate i

variable {r : ℕ} (net : Network r)

/-- Mass action rate of reaction `i`. -/
def flux (i : Fin r) (x : ℝ) : ℝ := net.rate i * x ^ net.input i

/-- Net change of the species in reaction `i`. -/
def jump (i : Fin r) : ℝ := (net.output i : ℝ) - net.input i

/-- The mass action vector field. -/
def field (x : ℝ) : ℝ := ∑ i, flux net i x * jump net i

def IsSolution (x : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = x ∧ ∀ t, 0 ≤ t → 0 < u t ∧ HasDerivWithinAt u (field net (u t)) (Set.Ici 0) t

/-- Asymptotic stability: equilibrium, Lyapunov stable, and attracting all nearby solutions. -/
def AsympStable (a : ℝ) : Prop :=
  field net a = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x > 0, |x - a| < δ → ∀ u, IsSolution net x u → ∀ t, 0 ≤ t → |u t - a| < ε) ∧
  ∃ δ > 0, ∀ x > 0, |x - a| < δ →
    (∃ u, IsSolution net x u) ∧ ∀ u, IsSolution net x u → Tendsto u atTop (𝓝 a)

/-- Left side of the Lyapunov function PDE. -/
noncomputable def pde (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, flux net i x * (1 - Real.exp (jump net i * deriv f x))

/-- Left side of the boundary condition at `0`, for the boundary complex set `{0}`. -/
noncomputable def boundary (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if net.input i = 0 then flux net i x else 0) -
    ∑ i, if net.output i = 0 then flux net i x * Real.exp (jump net i * deriv f x) else 0

theorem main : ∀ (r : ℕ) (net : Network r) (m : ℕ), 0 < m →
    (∀ i, net.output i = net.input i + m ∨ net.input i = net.output i + m) →
    ∀ a > 0, AsympStable net a →
      ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ (∀ x > 0, pde net f x = 0) ∧
        (((∃ i, net.output i = 0) ∨ ∀ i, net.input i ≠ 0) →
          Tendsto (boundary net f) (𝓝[>] 0) (𝓝 0)) ∧
        f a = 0 ∧ ∃ ε > 0, ∀ x > 0, |x - a| < ε → x ≠ a → 0 < f x ∧ deriv f x * field net x < 0 := by
  sorry

end OMA.S_arxiv_1911_03687_c2
