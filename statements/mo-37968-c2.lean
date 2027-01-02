-- corrects: mo-37968
import Mathlib

/-!
Are all these groups CAT(0) groups?, https://mathoverflow.net/questions/37968
Credit: @pankajarm
Partial answer: yes for M-spaces that are finite dimensional real normed spaces, with an arbitrary norm. This extends
the ℓ¹ example of the question. Every such space E, with m(x,y) = (x+y)/2, is an M-space, and every group acting
properly, isometrically and cocompactly on E is a CAT(0) group; the action is not assumed to be linear or affine or to
preserve m. In fact one linear isomorphism T from E to a Euclidean space turns all isometries of E at once into
Euclidean isometries. M-spaces that are not normed spaces are not covered; the general question stays open here.
CAT(0) is expressed as: geodesic, and every pair q, r has a midpoint satisfying the Bruhat-Tits (CN) inequality.
-/

namespace OMA.S_mo_37968_c2

/-- any two points are joined by a geodesic segment -/
def IsGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- `m` makes the geodesic space `X` an M-space -/
def IsMSpace (X : Type) [MetricSpace X] (m : X → X → X) : Prop :=
  IsGeodesic X ∧ (∀ x y, dist (m x y) x = dist x y / 2 ∧ dist (m x y) y = dist x y / 2) ∧
    ∀ x y z, dist (m x y) (m x z) ≤ dist y z / 2

/-- CAT(0): geodesic, with the CN inequality -/
def IsCAT0 (X : Type) [MetricSpace X] : Prop :=
  IsGeodesic X ∧ ∀ q r : X, ∃ m : X, dist q m = dist q r / 2 ∧ dist r m = dist q r / 2 ∧
    ∀ p : X, 2 * dist m p ^ 2 + dist q r ^ 2 / 2 ≤ dist p q ^ 2 + dist p r ^ 2

/-- the action by isometries `ρ` is proper and cocompact -/
def IsGeometric {G X : Type} [Group G] [MetricSpace X] (ρ : G →* (X ≃ᵢ X)) : Prop :=
  (∀ x : X, ∃ r > 0, {g : G | (ρ g '' Metric.ball x r ∩ Metric.ball x r).Nonempty}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ k ∈ K, ρ g k = x

def IsCAT0Group (G : Type) [Group G] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (ρ : G →* (X ≃ᵢ X)), IsCAT0 X ∧ IsGeometric ρ

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    IsMSpace E (fun x y => (1 / 2 : ℝ) • (x + y)) ∧
    (∃ (n : ℕ) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)), ∀ φ : E ≃ᵢ E, Isometry (T ∘ φ ∘ T.symm)) ∧
    (∀ (G : Type) [Group G] (ρ : G →* (E ≃ᵢ E)), IsGeometric ρ → IsCAT0Group G) := by sorry

end OMA.S_mo_37968_c2
