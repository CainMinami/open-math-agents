-- corrects: mo-419901
import Mathlib

/-!
MathOverflow 419901. All assertions are local at a boundary point. We use the
preferred charts of an arbitrary smooth manifold. In a chart with image U,
TU and T*U are represented by U × E and U × E' respectively. Values of
coordinate functions off U are immaterial. The kinetic energy convention
G = |β|²/2 scales the usual squared-norm field by a positive constant.
-/
namespace OMA.S_mo_419901_c2
open scoped Manifold ContDiff Topology
open Filter
noncomputable section

abbrev Cov (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- Smooth positive metric tensor and its inverse on a coordinate patch. -/
structure Patch (U : Set E) where
  flat : E → E →L[ℝ] Cov E
  sharp : E → Cov E →L[ℝ] E
  smoothFlat : ∀ x ∈ U, ContDiffAt ℝ ∞ flat x
  smoothSharp : ∀ x ∈ U, ContDiffAt ℝ ∞ sharp x
  symm : ∀ x ∈ U, ∀ v w, flat x v w = flat x w v
  pos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < flat x v v
  inv : ∀ x ∈ U, ∀ v, sharp x (flat x v) = v
  dualInv : ∀ x ∈ U, ∀ b, flat x (sharp x b) = b

/-- The coordinate tensors agree by pullback on every chart overlap. -/
structure Riemannian (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  atChart : ∀ p : M, Patch (chartAt E p).target
  compatibility : ∀ p q : M, ∀ x ∈ (chartAt E p).target,
    (chartAt E p).symm x ∈ (chartAt E q).source → ∀ v w : E,
    let F := (chartAt E q) ∘ (chartAt E p).symm
    (atChart p).flat x v w =
      (atChart q).flat (F x) (fderiv ℝ F x v) (fderiv ℝ F x w)

variable {U : Set E}

def kinetic (g : Patch U) (v x : E) := g.flat x v v / 2
def G (g : Patch U) (b : Cov E) (x : E) := b (g.sharp x b) / 2

/-- Canonical cotangent coordinates (∂_β G, -∂_x G). -/
def HG (g : Patch U) (z : E × Cov E) : E × Cov E :=
  (g.sharp z.1 z.2, -fderiv ℝ (G g z.2) z.1)

/-- H_G applied to the pullback of r by the cotangent projection. -/
def first (g : Patch U) (r : E → ℝ) (z : E × Cov E) :=
  fderiv ℝ r z.1 (HG g z).1

def second (g : Patch U) (r : E → ℝ) (z : E × Cov E) :=
  fderiv ℝ (first g r) z (HG g z)

/-- Affinely parametrized geodesic germ via the Euler–Lagrange equation
d/dt (gᵢⱼ ẋʲ) = ∂ᵢ(gⱼₖ ẋʲ ẋᵏ / 2) for the metric energy. -/
def Geodesic (g : Patch U) (x : ℝ → E) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ U ∧ DifferentiableAt ℝ x t ∧
    HasDerivAt (fun s => g.flat (x s) (deriv x s))
      (fderiv ℝ (kinetic g (deriv x t)) (x t)) t

def coord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (ρ : M → ℝ) (p : M) :=
  ρ ∘ (chartAt E p).symm

/-- Every nonstationary tangent geodesic has exactly quadratic contact and
lies outside the closed domain for all sufficiently small nonzero times. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (_ : 3 ≤ Module.finrank ℝ E)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold (𝓘(ℝ, E)) ∞ M] (g : Riemannian E M)
    (X : Set M) (_ : IsOpen X) (_ : IsConnected X) (ρ : M → ℝ),
    (∀ p : M, ∀ x ∈ (chartAt E p).target, ContDiffAt ℝ ∞ (coord E ρ p) x) →
    (∀ p ∈ X, 0 < ρ p) → (∀ p ∉ closure X, ρ p < 0) →
    (∀ p ∈ frontier X, ρ p = 0 ∧ fderiv ℝ (coord E ρ p) (chartAt E p p) ≠ 0) →
    (∀ p ∈ frontier X, ∀ b : Cov E, b ≠ 0 →
      first (g.atChart p) (coord E ρ p) (chartAt E p p, b) = 0 →
      second (g.atChart p) (coord E ρ p) (chartAt E p p, b) < 0) →
    ∀ γ : ℝ → M, γ 0 ∈ frontier X → ContinuousAt γ 0 →
      Geodesic (g.atChart (γ 0)) ((chartAt E (γ 0)) ∘ γ) →
      deriv ((chartAt E (γ 0)) ∘ γ) 0 ≠ 0 → deriv (ρ ∘ γ) 0 = 0 →
      deriv (deriv (ρ ∘ γ)) 0 < 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∉ closure X := by sorry

end
end OMA.S_mo_419901_c2
