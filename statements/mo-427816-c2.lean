-- corrects: mo-427816
import Mathlib

/-!
MathOverflow 427816. Finite-dimensional real spaces allow arbitrary numbers of
components (including realifications of complex systems). Operators are generated
by constant matrices, directional derivatives, sums and composition. Values off
the open ball are irrelevant. Polynomiality is tested on all affine lines.

The first assertion rules out unconditional transfer. Closed range and density of
polynomial cycles suffice. Closed range is necessary, and density of polynomial
cycles is necessary under smooth polynomial approximation of arbitrary inputs.
The two tests concern the first operator's range and the second operator's
homogeneous solutions separately. Neither asks for a smooth primitive of a cycle.
-/
namespace OMA.S_mo_427816_c2
open Filter Set
open scoped ContDiff

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Poly (f : E → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (l : F →L[ℝ] ℝ) (x v : E), ∃ p : Polynomial ℝ,
    ∀ t : ℝ, p.eval t = l (f (x + t • v))

noncomputable def diff (v : E) (f : E → F) (x : E) : F :=
  deriv (fun t : ℝ => f (x + t • v)) 0

inductive Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {U V : Type} → [NormedAddCommGroup U] → [NormedSpace ℝ U] →
    [NormedAddCommGroup V] → [NormedSpace ℝ V] → ((E → U) → E → V) → Prop
  | mat {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V) :
      Op E (fun f x => L (f x))
  | partialD {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (v : E) :
      Op E (diff (F := U) v)
  | add {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] {A B : (E → U) → E → V} :
      Op E A → Op E B → Op E (fun f x => A f x + B f x)
  | comp {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      {A : (E → U) → E → V} {B : (E → V) → E → W} :
      Op E B → Op E A → Op E (fun f => B (A f))

def Converges (s : Set E) (u : ℕ → E → F) (f : E → F) : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : (E → F) → E → Z),
    Op E T → ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn (fun i => T (u i)) (T f) atTop K

def DensePoly (s : Set E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ f : E → F, ContDiffOn ℝ ∞ f s → ∃ u : ℕ → E → F,
    (∀ i, Poly (u i)) ∧ Converges s u f

variable (A : (E → F) → E → G) (B : (E → G) → E → H) (s : Set E)

def ComplexOn : Prop :=
  ∀ u, ContDiffOn ℝ ∞ u s → ContDiffOn ℝ ∞ (A u) s ∧ EqOn (B (A u)) 0 s

def PolyExact : Prop :=
  (∀ u, Poly u → Poly (A u) ∧ B (A u) = 0) ∧
  ∀ f, Poly f → (B f = 0 ↔ ∃ u, Poly u ∧ A u = f)

def SmoothExact : Prop :=
  ∀ f, ContDiffOn ℝ ∞ f s →
    (EqOn (B f) 0 s ↔ ∃ u, ContDiffOn ℝ ∞ u s ∧ EqOn (A u) f s)

def ClosedRangeOn : Prop :=
  ∀ (u : ℕ → E → F) (f : E → G), (∀ i, ContDiffOn ℝ ∞ (u i) s) →
    ContDiffOn ℝ ∞ f s → Converges s (fun i => A (u i)) f →
    ∃ v, ContDiffOn ℝ ∞ v s ∧ EqOn (A v) f s

def DenseCycles : Prop :=
  ∀ f, ContDiffOn ℝ ∞ f s → EqOn (B f) 0 s → ∃ p : ℕ → E → G,
    (∀ i, Poly (p i) ∧ B (p i) = 0) ∧ Converges s p f

def UnconditionalTransfer : Prop :=
  ∀ (X U V W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D₁ : (X → U) → X → V) (D₂ : (X → V) → X → W) (a : X) (r : ℝ), 0 < r →
    let S := Metric.ball a r
    Op X D₁ → Op X D₂ → ComplexOn D₁ D₂ S → PolyExact D₁ D₂ →
    SmoothExact D₁ D₂ S

def TransferCriterion : Prop :=
  ∀ (X U V W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D₁ : (X → U) → X → V) (D₂ : (X → V) → X → W) (a : X) (r : ℝ), 0 < r →
    let S := Metric.ball a r
    Op X D₁ → Op X D₂ → ComplexOn D₁ D₂ S → PolyExact D₁ D₂ →
    (SmoothExact D₁ D₂ S → ClosedRangeOn D₁ S ∧ (DensePoly S U → DenseCycles D₂ S)) ∧
    (ClosedRangeOn D₁ S → DenseCycles D₂ S → SmoothExact D₁ D₂ S)

theorem main : ¬ UnconditionalTransfer ∧ TransferCriterion := by sorry
end OMA.S_mo_427816_c2
