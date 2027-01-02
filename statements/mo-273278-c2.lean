-- corrects: mo-273278
import Mathlib

/-!
# Amenable Banach algebras and the Hausdorff property of zeroth homology

https://mathoverflow.net/questions/273278

The algebra need not have a unit. The two bounded bilinear actions are written
`L a x = a · x` and `R a x = x · a`. For the completed projective tensor product
we use its isometric universal property in the category of Banach spaces.
-/

namespace OMA.S_mo_273278_c2

variable {𝕜 : Type} [RCLike 𝕜] {A : Type} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def IsBimodule (L R : A →L[𝕜] X →L[𝕜] X) : Prop :=
  (∀ a b x, L (a * b) x = L a (L b x)) ∧
  (∀ a b x, R (a * b) x = R b (R a x)) ∧
  (∀ a b x, L a (R b x) = R b (L a x))

/-- Every bounded derivation into the dual of any Banach bimodule is inner.
The dual actions are evaluated on the predual variable y. -/
def Amenable (𝕜 A : Type) [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (L R : A →L[𝕜] Y →L[𝕜] Y), IsBimodule L R →
    ∀ D : A →L[𝕜] Y →L[𝕜] 𝕜,
      (∀ a b y, D (a * b) y = D b (R a y) + D a (L b y)) →
      ∃ φ : Y →L[𝕜] 𝕜, ∀ a y, D a y = φ (L a y) - φ (R a y)

/-- The contraction τ sends (a,x) to a ⊗ x in the Banach space T.
Every bounded bilinear map extends uniquely, with no increase in norm. -/
def IsProjectiveTensor {T : Type} [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    (τ : A →L[𝕜] X →L[𝕜] T) : Prop :=
  ‖τ‖ ≤ 1 ∧ ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (B : A →L[𝕜] X →L[𝕜] Z), ∃ f : T →L[𝕜] Z,
    (∀ a x, f (τ a x) = B a x) ∧ ‖f‖ ≤ ‖B‖ ∧
    ∀ g : T →L[𝕜] Z, (∀ a x, g (τ a x) = B a x) → g = f

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (A : Type) [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
      [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A], Amenable 𝕜 A →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (L R : A →L[𝕜] X →L[𝕜] X), IsBimodule L R →
    ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace 𝕜 T] [CompleteSpace T]
      (τ : A →L[𝕜] X →L[𝕜] T), IsProjectiveTensor τ →
    ∃ d₀ : T →L[𝕜] X, (∀ a x, d₀ (τ a x) = L a x - R a x) ∧
      IsClosed (Set.range d₀) := by sorry

end OMA.S_mo_273278_c2
