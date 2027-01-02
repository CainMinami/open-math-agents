-- corrects: mo-316543
import Mathlib

/-!
An open problem in Sobolev spaces, https://mathoverflow.net/questions/316543
Credit: @pankajarm
Background result: the open problem itself is not settled. `main` proves the interpolation step that does hold on
every bounded open `Ω`, and says exactly what is missing. Let one linear operator `E` be a bounded extension operator for
`W^{1,p}(Ω)` and for `W^{1,q}(Ω)`. Then
(1) Peetre's `K`-functional of `f` for the pair `W^{1,p}(Ω), W^{1,q}(Ω)` and that of `E f` for the pair on `ℝⁿ` agree up
to a constant, and so do the norms of the real interpolation spaces with parameters `θ, s`;
(2) let `p < r < q` and suppose that on `ℝⁿ` the interpolation norm with parameters `θ, r` is equivalent to the norm of
`W^{1,r}` (an explicit hypothesis, `InterpolatesOnSpace`, not proved here; DeVore and Scherer, for
`1/r = (1-θ)/p + θ/q`). Then `E` is a bounded extension operator for `W^{1,r}(Ω)` if and only if the interpolation norm
on `Ω` is at most a constant times the norm of `W^{1,r}(Ω)`.
Weak gradients are tested against smooth functions with compact support in `Ω`. The use of `K`-interpolation is from
the comments of Hannes and Piotr Hajlasz.
-/

namespace OMA.S_mo_316543_c2

open MeasureTheory
open scoped NNReal ENNReal ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `g` is the weak gradient of `f` on `Ω`. -/
def HasWeakGradient {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ) (g : Fin n → Space n → ℝ) : Prop :=
  ∀ i (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = -(∫ x in Ω, g i x * φ x)

/-- `f` is in `W^{1,p}(Ω)` with weak gradient `g`. -/
def IsSobolev {n : ℕ} (Ω : Set (Space n)) (p : ℝ≥0∞) (f : Space n → ℝ) (g : Fin n → Space n → ℝ) : Prop :=
  MemLp f p (volume.restrict Ω) ∧ (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧ HasWeakGradient Ω f g

/-- The norm of `W^{1,p}(Ω)`. -/
noncomputable def sobolevNorm {n : ℕ} (Ω : Set (Space n)) (p : ℝ≥0∞) (f : Space n → ℝ)
    (g : Fin n → Space n → ℝ) : ℝ≥0∞ :=
  eLpNorm f p (volume.restrict Ω) + ∑ i, eLpNorm (g i) p (volume.restrict Ω)

/-- `E` is a bounded extension operator from `W^{1,p}(Ω)` to `W^{1,p}(ℝⁿ)`. -/
def IsExtension {n : ℕ} (E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)) (Ω : Set (Space n)) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f g, IsSobolev Ω p f g → E f =ᵐ[volume.restrict Ω] f ∧
    ∃ h, IsSobolev Set.univ p (E f) h ∧ sobolevNorm Set.univ p (E f) h ≤ C * sobolevNorm Ω p f g

/-- `f` is in `W^{1,p}(Ω) + W^{1,q}(Ω)`. -/
def InSum {n : ℕ} (Ω : Set (Space n)) (p q : ℝ≥0∞) (f : Space n → ℝ) : Prop :=
  ∃ f₀ g₀ f₁ g₁, IsSobolev Ω p f₀ g₀ ∧ IsSobolev Ω q f₁ g₁ ∧ f =ᵐ[volume.restrict Ω] f₀ + f₁

/-- Peetre's `K`-functional of the pair `W^{1,p}(Ω), W^{1,q}(Ω)`. -/
noncomputable def K {n : ℕ} (Ω : Set (Space n)) (p q : ℝ≥0∞) (t : ℝ≥0) (f : Space n → ℝ) : ℝ≥0∞ :=
  sInf {c | ∃ f₀ g₀ f₁ g₁, IsSobolev Ω p f₀ g₀ ∧ IsSobolev Ω q f₁ g₁ ∧
    f =ᵐ[volume.restrict Ω] f₀ + f₁ ∧ c = sobolevNorm Ω p f₀ g₀ + t * sobolevNorm Ω q f₁ g₁}

/-- The norm of the real interpolation space: the `L^s(dt/t)` norm of `t^(-θ) K(t,f)` on `(0,∞)`. -/
noncomputable def interpNorm {n : ℕ} (Ω : Set (Space n)) (p q : ℝ≥0∞) (θ s : ℝ) (f : Space n → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Set.Ioi (0 : ℝ), (ENNReal.ofReal (t ^ (-θ)) * K Ω p q t.toNNReal f) ^ s * ENNReal.ofReal t⁻¹) ^ (1 / s)

/-- On `ℝⁿ` the interpolation norm with parameters `θ, r` is equivalent to the norm of `W^{1,r}`. -/
def InterpolatesOnSpace (n : ℕ) (p q : ℝ≥0∞) (θ : ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ A : ℝ≥0, ∀ u : Space n → ℝ,
    (∀ h, IsSobolev Set.univ r u h →
      interpNorm Set.univ p q θ r.toReal u ≤ A * sobolevNorm Set.univ r u h) ∧
    (interpNorm Set.univ p q θ r.toReal u < ⊤ →
      ∃ h, IsSobolev Set.univ r u h ∧ sobolevNorm Set.univ r u h ≤ A * interpNorm Set.univ p q θ r.toReal u)

theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ p q : ℝ≥0∞, 1 ≤ p → p < q → ∀ E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ),
        IsExtension E Ω p → IsExtension E Ω q →
          (∃ C : ℝ≥0, ∀ f, InSum Ω p q f →
            (∀ t, K Ω p q t f ≤ K Set.univ p q t (E f) ∧ K Set.univ p q t (E f) ≤ C * K Ω p q t f) ∧
            ∀ θ s : ℝ, 0 < s → interpNorm Ω p q θ s f ≤ interpNorm Set.univ p q θ s (E f) ∧
              interpNorm Set.univ p q θ s (E f) ≤ C * interpNorm Ω p q θ s f) ∧
          (∀ (r : ℝ≥0∞) (θ : ℝ), p < r → r < q → InterpolatesOnSpace n p q θ r →
            (IsExtension E Ω r ↔ ∃ B : ℝ≥0, ∀ f g, IsSobolev Ω r f g →
              interpNorm Ω p q θ r.toReal f ≤ B * sobolevNorm Ω r f g)) := by sorry

end OMA.S_mo_316543_c2
