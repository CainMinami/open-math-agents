-- corrects: mo-245231
import Mathlib

namespace OMA.S_mo_245231_c2

open MeasureTheory Set
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev L2 (n : ℕ) (Ω : Set (E n)) (F : Type) [NormedAddCommGroup F] :=
  Lp F 2 (volume.restrict Ω)

def WeakGradient {n : ℕ} (Ω : Set (E n))
    (f : L2 n Ω ℝ) (g : L2 n Ω (E n)) : Prop :=
  ∀ φ : E n → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : E n, (∫ x in Ω, f x * fderiv ℝ φ x v) =
      -(∫ x in Ω, inner ℝ (g x) v * φ x)

/-- An isometric realization of the entire weak derivative graph with its
usual Sobolev norm. J gives the function and D its weak gradient. -/
def SobolevModel {n : ℕ} {Ω : Set (E n)} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] L2 n Ω ℝ) (D : H →L[ℝ] L2 n Ω (E n)) : Prop :=
  (∀ f g, WeakGradient Ω f g ↔ ∃ x, J x = f ∧ D x = g) ∧
  ∀ x, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖D x‖ ^ 2

def Generates {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  ∃ S : ℝ → H →L[ℝ] H, (∀ x, S 0 x = x) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s+t) x = S s (S t x)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, ‖S t x‖ ≤ ‖x‖) ∧
    (∀ x, ContinuousOn (fun t => S t x) (Ici 0)) ∧
    ∀ x y, HasDerivWithinAt (fun t => S t x) y (Ici 0) 0 ↔
      ∃ z : A.domain, (z : H) = x ∧ A z = y

/-- A perturbation criterion for https://mathoverflow.net/questions/245231.
C is a Poincaré constant in the full Sobolev norm modulo the gradient
kernel. The generator preserves that kernel and differs from scalar
damping by at most ε in the Sobolev operator norm. The control and mild
solution play no role in this inequality on the generator domain. -/
theorem main :
    ∀ (n : ℕ) [NeZero n] (Ω : Set (E n)), IsOpen Ω → Bornology.IsBounded Ω →
    Ω.Nonempty → IsConnected Ω →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : H →L[ℝ] L2 n Ω ℝ) (D : H →L[ℝ] L2 n Ω (E n))
      (A : H →ₗ.[ℝ] H), SobolevModel J D → Generates A →
    ∀ C ε a : ℝ, 0 < C → 0 ≤ ε → 0 < a → ε * C ≤ a →
      (∀ x : A.domain, ∃ c : A.domain, D (c : H) = 0 ∧
        ‖((x - c : A.domain) : H)‖ ≤ C * ‖D (x : H)‖) →
      (∀ c : A.domain, D (c : H) = 0 → D (A c) = 0) →
      (∀ z : A.domain, ‖A z + a • (z : H)‖ ≤ ε * ‖(z : H)‖) →
      ∀ x : A.domain, inner ℝ ((D.adjoint.comp D) (A x)) (x : H) ≤
        -(a - ε * C) * ‖D (x : H)‖ ^ 2 ∧
        inner ℝ ((D.adjoint.comp D) (A x)) (x : H) ≤ 0 := by
  sorry

end
end OMA.S_mo_245231_c2
