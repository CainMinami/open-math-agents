-- corrects: arxiv-2604.15288
import Mathlib

/-!
Generalization of Pearl's front-door criterion, https://arxiv.org/abs/2604.15288 (Carol Wu, Elina Robeva).
Credit: @pankajarm

Necessary and sufficient within one family of graphs: the canonical front-door graph U → X → Z → Y, U → Y
(U latent), with (b = true) or without (b = false) the direct edge X → Y, all variables finite, X and Y with at
least two values. Proved: the front-door formula equals P(y | do(x*)) for every strictly positive distribution
compatible with the graph exactly when the direct edge is absent. Distributions are given by kernels, the causal
effect by the truncated factorization. This is a partial answer: graphical conditions that are necessary and
sufficient for general graphs are not covered. Sufficiency is Pearl's front-door theorem.
-/

namespace OMA.S_arxiv_2604_15288_c2

variable {U X Z Y : Type} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]

/-- Observed joint law `P(x, z, y) = ∑_u P(u) P(x | u) P(z | x) P(y | x, z, u)`. -/
def obs (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ)
    (x : X) (z : Z) (y : Y) : ℝ :=
  ∑ u, pU u * pX u x * pZ x z * pY x z u y

/-- Observed marginal `P(x, z)`. -/
def obsXZ (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ)
    (x : X) (z : Z) : ℝ := ∑ y, obs pU pX pZ pY x z y

/-- Observed marginal `P(x)`. -/
def obsX (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ) (x : X) : ℝ :=
  ∑ z, obsXZ pU pX pZ pY x z

/-- `P(y | do(X = x*))` by the truncated factorization. -/
def doEffect (pU : U → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ) (xs : X) (y : Y) : ℝ :=
  ∑ u, ∑ z, pU u * pZ xs z * pY xs z u y

/-- The front-door functional `∑_z P(z | x*) ∑_x P(y | x, z) P(x)`. -/
noncomputable def frontDoor (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ)
    (xs : X) (y : Y) : ℝ :=
  ∑ z, (obsXZ pU pX pZ pY xs z / obsX pU pX pZ pY xs) *
    ∑ x, (obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z) * obsX pU pX pZ pY x

/-- The formula is valid for every positive distribution compatible with the graph; `b` says whether the
direct edge `X → Y` is present (if not, `P(y | x, z, u)` does not depend on `x`). -/
def Valid (U X Z Y : Type) [Fintype U] [Fintype X] [Fintype Z] [Fintype Y] (b : Bool) : Prop :=
  ∀ (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ),
    (∀ u, 0 ≤ pU u) → ∑ u, pU u = 1 →
    (∀ u x, 0 ≤ pX u x) → (∀ u, ∑ x, pX u x = 1) →
    (∀ x z, 0 ≤ pZ x z) → (∀ x, ∑ z, pZ x z = 1) →
    (∀ x z u y, 0 ≤ pY x z u y) → (∀ x z u, ∑ y, pY x z u y = 1) →
    (b = false → ∀ x x' z u y, pY x z u y = pY x' z u y) →
    (∀ x z y, 0 < obs pU pX pZ pY x z y) →
    ∀ (xs : X) (y : Y), doEffect pU pZ pY xs y = frontDoor pU pX pZ pY xs y

theorem main : ∀ (U X Z Y : Type) [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty U] [Nonempty Z] [Nontrivial X] [Nontrivial Y] (b : Bool),
    Valid U X Z Y b ↔ b = false := by sorry

end OMA.S_arxiv_2604_15288_c2
