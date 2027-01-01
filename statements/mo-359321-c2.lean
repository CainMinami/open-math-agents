-- corrects: mo-359321
import Mathlib

open Bundle Manifold Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_359321_c2

/-!
The geodesic endpoint map is expressed in any smooth auxiliary frame B.
Only a neighborhood of the prescribed initial data is needed. A geodesic
is characterized metrically by being locally distance minimizing with
constant speed. The given orthonormal frame e fixes the orientation.
The Riemannian volume factor is the absolute value of the signed determinant.
-/

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type} [EMetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]


def SmoothFrame (F : ∀ x : M, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ u : E, ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞ (fun x : M => (⟨x, F x u⟩ : TangentBundle 𝓘(ℝ, E) M))

def GeodesicTo (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (t : ℝ) (y : M) : Prop :=
  ∃ (c : ℝ → M) (s : Set ℝ), IsOpen s ∧ uIcc 0 t ⊆ s ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c s ∧ c 0 = x ∧ c t = y ∧
    (⟨c 0, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ ∧
    ∃ speed : ℝ, 0 ≤ speed ∧ ∀ r ∈ s, ∃ U ∈ 𝓝 r, U ⊆ s ∧
      ∀ p ∈ U, ∀ q ∈ U, edist (c p) (c q) = ENNReal.ofReal (speed * |p - q|)

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [smoothMetric : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [distanceMetric : IsRiemannianManifold 𝓘(ℝ, E) M]

def inFrame (e : ∀ x : M, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x y : M) (L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) y) : E →ₗ[ℝ] E :=
  (e y).symm.toLinearEquiv.toLinearMap.comp (L.toLinearMap.comp (e x).toLinearEquiv.toLinearMap)

include smoothMetric distanceMetric in
theorem main : ∀ {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (k : Fin d)
    (e B : ∀ x : M, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) (he : SmoothFrame e) (hB : SmoothFrame B)
    (orth : ∀ x : M, ∀ u v : E, inner ℝ (e x u) (e x v) = inner ℝ u v)
    (t : ℝ) (a : M → E) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a)
    (vel : ∀ x, B x (a x) = Real.sqrt d • e x (b k))
    (G : M × E → M)
    (geo : ∀ x, ∀ᶠ z in 𝓝 (x, a x), GeodesicTo z.1 (B z.1 z.2) t (G z))
    (hG : ∀ x, MDifferentiableAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) G (x, a x)) (x : M),
    let φ := fun p => G (p, a p)
    let P := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun p => G (p, a x)) x
    let Q := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun u => G (x, u)) (a x)
    GeodesicTo x (Real.sqrt d • e x (b k)) t (φ x) ∧
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ∧
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x = P + Q.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a x) ∧
    LinearMap.det (inFrame e x (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) =
      Matrix.det (Matrix.of fun i j : Fin d => inner ℝ (e (φ x) (b i))
        (P (e x (b j)) + Q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a x (e x (b j))))) := by
  sorry

end
end OMA.S_mo_359321_c2
