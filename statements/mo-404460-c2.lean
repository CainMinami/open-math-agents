-- corrects: mo-404460
import Mathlib

/-!
MathOverflow 404460, including the request for an expansion as ε tends to zero.

Work throughout in the first normal chart x. Thus U denotes x(U), p = 0,
the initial frame is the identity, and m below denotes x(m). This loses no
generality since the entire construction takes place in this chart. Γ is the
Christoffel bilinear map, with no symmetry assumed. D is the open domain of
initial data for geodesics staying in U up to time one. X is their endpoint
map in x coordinates. Smooth maps are only used on their indicated domains.
-/
namespace OMA.S_mo_404460_c2

open Filter Set Asymptotics
open scoped Topology ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Geometry where
  U : Set E
  isOpenU : IsOpen U
  origin : (0 : E) ∈ U
  Γ : E → E →L[ℝ] E →L[ℝ] E
  smoothΓ : ContDiffOn ℝ ∞ Γ U
  D : Set (E × E)
  isOpenD : IsOpen D
  X : E × E → E
  smoothX : ContDiffOn ℝ ∞ X D
  source : ∀ a v, (a, v) ∈ D → a ∈ U
  zero : ∀ a ∈ U, (a, 0) ∈ D ∧ X (a, 0) = a
  radial : ∀ a v, (a, v) ∈ D →
    let c := fun s : ℝ => X (a, s • v)
    HasDerivAt c v 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (a, s • v) ∈ D ∧ c s ∈ U ∧
      HasDerivAt (deriv c) (-(Γ (c s) (deriv c s) (deriv c s))) s
  base : ∀ v, (0, v) ∈ D ↔ v ∈ U
  normal : ∀ v ∈ U, X (0, v) = v

variable {E}

/-- Smooth extensions at the ends of the parameter interval are understood.
The frame equation is the parallel transport equation in the first chart. -/
structure Transport (G : Geometry E) (ε : ℝ) where
  positive : 0 < ε
  γ : ℝ → E
  u : ℝ → E →L[ℝ] E
  start : γ 0 = 0
  initial : u 0 = ContinuousLinearMap.id ℝ E
  curve : ∀ t ∈ Icc 0 ε, γ t ∈ G.U ∧ ContDiffAt ℝ ∞ γ t
  frame : ∀ t ∈ Icc 0 ε, Function.Bijective (u t) ∧ ContDiffAt ℝ ∞ u t
  parallel : ∀ t ∈ Icc 0 ε, ∀ v,
    HasDerivAt (fun s => u s v) (-(G.Γ (γ t) (deriv γ t) (u t v))) t

variable {G : Geometry E} {ε : ℝ}

noncomputable def dataAt (P : Transport G ε) (t : ℝ) (v : E) : E × E :=
  (P.γ t, P.u t v)

/-- In a normal neighborhood the geodesic to each point staying in U is
unique. The inverse chart is expressed in the transported frame. -/
def NormalAt (P : Transport G ε) (t : ℝ) (y : E → E) : Prop :=
  ContDiffOn ℝ ∞ y G.U ∧
  (∀ m ∈ G.U, dataAt P t (y m) ∈ G.D ∧ G.X (dataAt P t (y m)) = m) ∧
  (∀ v, dataAt P t v ∈ G.D → y (G.X (dataAt P t v)) = v)

/-- Endpoint variation of the geodesic with parallel initial velocity m. -/
noncomputable def variation (P : Transport G ε) (m : E) : E :=
  fderiv ℝ G.X (0, m) (deriv P.γ 0, -(G.Γ 0 (deriv P.γ 0) m))

/-- Exact transition at ε and first variation for fixed m. The local branch
z(t) exists even if U is not normal at every intermediate base point.
Whenever it is normal, z(t) is precisely the moving coordinate of m. -/
theorem main : ∀ [FiniteDimensional ℝ E] (P : Transport G ε) (y : E → E),
    NormalAt P ε y → ∀ m ∈ G.U,
    (∀ v, y m = v ↔ dataAt P ε v ∈ G.D ∧ G.X (dataAt P ε v) = m) ∧
    ∃ z : ℝ → E, z 0 = m ∧
      (∀ᶠ t in 𝓝 0, dataAt P t (z t) ∈ G.D ∧ G.X (dataAt P t (z t)) = m ∧
        ∀ w, NormalAt P t w → w m = z t) ∧
      HasDerivAt z (-variation P m) 0 ∧
      (fun t => z t - m + t • variation P m) =o[𝓝 0] (fun t : ℝ => t) := by sorry

end OMA.S_mo_404460_c2
