-- corrects: mo-340171
import Mathlib

/-!
Gal Yehoshua, https://mathoverflow.net/questions/340171
We ask the untwisted question for proper real parabolics, with the GP1
convention and representation definitions adapted from mo-340171 (@evnsnclr).
Both signs occur. The flag has a nonzero step and its stabilizer is proper.
The radical must contain a nonidentity element. We use the underlying sets
of the stabilizer and its unipotent radical. On the completed flag, requiring
(g - 1)B to lie in some strictly lower step for every nonzero B is equivalent
to acting trivially on every successive quotient, since the chain is finite.
The subsequent proposed character twist concerns a different subgroup.
-/

namespace OMA.S_mo_340171_c2

open Filter
open scoped ContDiff Matrix.Norms.Elementwise



abbrev Index (p q : ℕ) := Fin p ⊕ Fin q

abbrev RealVectors (p q : ℕ) := Index p q → ℝ

abbrev RealMatrices (p q : ℕ) := Matrix (Index p q) (Index p q) ℝ

def form (p q : ℕ) (x y : RealVectors p q) : ℝ :=
  (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) -
    (∑ i : Fin q, x (Sum.inr i) * y (Sum.inr i))

def formIsometries {n : Type} [Fintype n] [DecidableEq n] (B : (n → ℝ) → (n → ℝ) → ℝ) :
    Subgroup (Matrix.SpecialLinearGroup n ℝ) where
  carrier := {g | ∀ x y, B (g.toLin' x) (g.toLin' y) = B x y}
  one_mem' := by
    intro x y
    simp
  mul_mem' := by
    intro g h hg hh x y
    change B ((Matrix.SpecialLinearGroup.toLin' (g * h)) x)
      ((Matrix.SpecialLinearGroup.toLin' (g * h)) y) = B x y
    rw [map_mul]
    change B (g.toLin' (h.toLin' x)) (g.toLin' (h.toLin' y)) = B x y
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg x y
    have h := hg (g⁻¹.toLin' x) (g⁻¹.toLin' y)
    have cancel (z : n → ℝ) : g.toLin' (g⁻¹.toLin' z) = z := by
      change (g.toLin' * g⁻¹.toLin') z = z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [cancel, cancel] at h
    exact h.symm

abbrev SO (p q : ℕ) := formIsometries (form p q)

def act {p q : ℕ} (g : SO p q) : RealVectors p q ≃ₗ[ℝ] RealVectors p q :=
  g.val.toLin'

def matrix {p q : ℕ} (g : SO p q) : RealMatrices p q :=
  g.val.val

def maximalCompact (p q : ℕ) : Subgroup (SO p q) :=
  (formIsometries (fun x y : RealVectors p q => ∑ i, x i * y i)).comap (SO p q).subtype

def orthogonalComplement {p q : ℕ} (W : Submodule ℝ (RealVectors p q)) :
    Set (RealVectors p q) :=
  {v | ∀ w ∈ W, form p q v w = 0}

def completedFlag {p q : ℕ} (F : Set (Submodule ℝ (RealVectors p q))) :
    Set (Set (RealVectors p q)) :=
  {{0}, Set.univ} ∪
    ((fun W : Submodule ℝ (RealVectors p q) => (W : Set (RealVectors p q))) '' F) ∪
    (orthogonalComplement '' F)

def parabolic {p q : ℕ} (F : Set (Submodule ℝ (RealVectors p q))) : Set (SO p q) :=
  {g | ∀ W ∈ F, ∀ x ∈ W, act g x ∈ W}

def radical {p q : ℕ} (F : Set (Submodule ℝ (RealVectors p q))) : Set (SO p q) :=
  {g | g ∈ parabolic F ∧ ∀ B ∈ completedFlag F, B ≠ {0} →
    ∃ A ∈ completedFlag F, A ⊂ B ∧ ∀ x ∈ B, act g x - x ∈ A}

def ProperFlag {p q : ℕ} (F : Set (Submodule ℝ (RealVectors p q))) : Prop :=
  F.Nonempty ∧ F.Finite ∧ IsChain (· ≤ ·) F ∧
  (∀ W ∈ F, W ≠ ⊥ ∧ ∀ x ∈ W, ∀ y ∈ W, form p q x y = 0) ∧
  parabolic F ≠ Set.univ ∧ ∃ g ∈ radical F, g ≠ 1

def TopologicallyIrreducible {G E : Type} [Monoid G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (π : Representation ℂ G E) : Prop :=
  Nontrivial E ∧ ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
    (∀ g x, x ∈ W → π g x ∈ W) → W = ⊥ ∨ W = ⊤

def Admissible {p q : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ (k : ℕ) (σ : Representation ℂ (maximalCompact p q) (Fin k → ℂ)),
    Continuous (fun z : maximalCompact p q × (Fin k → ℂ) => σ z.1 z.2) →
    TopologicallyIrreducible σ →
      FiniteDimensional ℂ (Representation.IntertwiningMap σ (π.comp (maximalCompact p q).subtype))

def Smooth {p q : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ (v : E) (l : E →L[ℂ] ℂ) (g : SO p q),
    ∃ f : RealMatrices p q → ℂ, ContDiff ℝ ∞ f ∧
      ∀ᶠ h in nhds g, f (matrix h) = l (π h v)

def ModerateGrowth {p q : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ s : Seminorm ℂ E, Continuous s →
    ∃ (t : Seminorm ℂ E) (d : ℕ), Continuous t ∧
      ∀ g v, s (π g v) ≤ (1 + ‖matrix g‖ + ‖matrix g⁻¹‖) ^ d * t v

def invariantFunctionals {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (U : Set G) (π : Representation ℂ G E) : Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {l | ∀ g ∈ U, ∀ v, l (π g v) = l v}
  zero_mem' := by simp
  add_mem' := by
    intro l m hl hm g hg v
    change l (π g v) + m (π g v) = l v + m v
    rw [hl g hg v, hm g hg v]
  smul_mem' := by
    intro c l hl g hg v
    change c • l (π g v) = c • l v
    rw [hl g hg v]

def IsGelfandPair {p q : ℕ} (U : Set (SO p q)) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [CompleteSpace E],
    (∃ s : ℕ → Seminorm ℂ E, WithSeminorms s) →
    ∀ π : Representation ℂ (SO p q) E,
      Continuous (fun z : SO p q × E => π z.1 z.2) →
      Smooth π → ModerateGrowth π → Admissible π → TopologicallyIrreducible π →
      Module.rank ℂ (invariantFunctionals U π) ≤ 1

theorem main : ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ F : Set (Submodule ℝ (RealVectors p q)), ProperFlag F →
      IsGelfandPair (radical F) := by sorry

end OMA.S_mo_340171_c2
