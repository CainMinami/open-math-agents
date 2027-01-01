-- corrects: mo-315481
import Mathlib

namespace OMA.S_mo_315481_c2

open MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev T := sphere (0 : Plane) 1
abbrev S := sphere (0 : Space) 1
abbrev arc : Measure T := (volume : Measure Plane).toSphere
abbrev area : Measure S := (volume : Measure Space).toSphere

/-- An orthonormal parametrization of the entire great circle normal to n. -/
structure Frame (n : S) where
  axes : Plane →ₗᵢ[ℝ] Space
  plane : Set.range axes = {x | ⟪n.val, x⟫ = 0}

def Frame.point {n : S} (a : Frame n) (u : T) : S :=
  ⟨a.axes u.val, by simpa [mem_sphere_zero_iff_norm] using u.property⟩

/-- Unnormalized great-circle integral, used on continuous tests and on
representatives of square-integrable functions (then read almost everywhere). -/
def funk (g : S → ℝ) (n : S) (a : Frame n) : ℝ :=
  ∫ u, g (a.point u) ∂arc

def funkL2 (g : Lp ℝ 2 area) (n : S) (a : Frame n) : ℝ := funk g n a

/-- A regular C¹ embedding with a continuous choice of great-circle frames.
The parameter measure is circle length, so the density includes the speed. -/
structure Curve where
  γ : C(T, S)
  embedding : Topology.IsEmbedding γ
  regular : ∃ G : Plane → Space, ContDiff ℝ 1 G ∧
    ∀ t : T, G t.val = (γ t).val ∧
      ∀ v : Plane, ⟪t.val, v⟫ = 0 → fderiv ℝ G t.val v = 0 → v = 0
  finite : ∀ n : S, {t : T | ⟪n.val, (γ t).val⟫ = 0}.Finite
  frame : ∀ t, Frame (γ t)
  joint : Continuous (fun p : T × T => (frame p.1).point p.2)

def traceF (c : Curve) (φ : C(S, ℝ)) : C(T, ℝ) :=
  ⟨fun t => funk φ (c.γ t) (c.frame t), by
    simpa only [Measure.restrict_univ, funk] using
      (continuous_parametric_integral_of_continuous (μ := arc)
        (f := fun t u => φ ((c.frame t).point u))
        (φ.continuous.comp c.joint) isCompact_univ)⟩

abbrev Density := Lp ℝ 2 arc

/-- The transpose extension of Funk to the pushforward of ρ(t) dt by γ,
tested against arbitrary continuous functions on the sphere. -/
def curveFunk (c : Curve) (ρ : Density) (φ : C(S, ℝ)) : ℝ :=
  ∫ t, ρ t * traceF c φ t ∂arc

/-- A dual norm criterion for an integrable function to be the Funk
transform of a signed curve density, with the same bound on its L² norm.
No pointwise convention at tangent circles is needed. -/
theorem main :
    ∀ (c : Curve) (f : S → ℝ), Integrable f area → ∀ M : ℝ, 0 ≤ M →
      ( (∀ φ : C(S, ℝ), |∫ n, φ n * f n ∂area| ≤
          M * ‖ContinuousMap.toLp 2 arc ℝ (traceF c φ)‖) ↔
        ∃ ρ : Density, ‖ρ‖ ≤ M ∧
          ∀ φ : C(S, ℝ), (∫ n, φ n * f n ∂area) = curveFunk c ρ φ ) := by sorry

end
end OMA.S_mo_315481_c2
