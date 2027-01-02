-- corrects: mo-292414
import Mathlib

/-!
MathOverflow 292414, https://mathoverflow.net/questions/292414

The author specifies reduced irreducible locally closed varieties. We work more
generally on quasi-compact integral schemes admitting an ample invertible sheaf
(the intrinsic quasi-projectivity criterion for varieties over a field).

Use the transition-function definition of a line bundle. Choose one trivializing
neighborhood of each point. Every nonempty open contains the generic point, so
the transition functions can be compared in the function field without losing
information. The reverse transition gives the regular inverse on each overlap.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace OMA.S_mo_292414_c2

variable (X : Scheme) [IsIntegral X]

abbrev valAt (U : X.Opens) (h : Nonempty U) (s : Γ(X, U)) : X.functionField :=
  X.germToFunctionField U s

def RegularOn (U : X.Opens) (a : X.functionField) : Prop :=
  ∀ h : Nonempty U, ∃ s : Γ(X, U), valAt X U h s = a

structure Line where
  U : X → X.Opens
  mem : ∀ i, i ∈ U i
  g : X → X → X.functionField
  reg : ∀ i j, RegularOn X (U i ⊓ U j) (g i j)
  diag : ∀ i, g i i = 1
  cocycle : ∀ i j k, g i j * g j k = g i k

def unitLine : Line X where
  U := fun _ => ⊤
  mem := fun _ => trivial
  g := fun _ _ => 1
  reg := by intro i j h; exact ⟨1, map_one (X.germToFunctionField (⊤ ⊓ ⊤)).hom⟩
  diag := fun _ => rfl
  cocycle := fun _ _ _ => one_mul _

variable {X}

def coeff (L : Line X) (s : ∀ i, Γ(X, L.U i)) (i : X) : X.functionField :=
  valAt X (L.U i) ⟨i, L.mem i⟩ (s i)

/-- Local coordinates for global sections of the integer tensor power.
For degree -1 these are precisely local multipliers of maps to the structure sheaf. -/
def Glues (L : Line X) (n : ℤ) (s : ∀ i, Γ(X, L.U i)) : Prop :=
  ∀ i j, coeff L s i = L.g i j ^ n * coeff L s j

def HasDual (L : Line X) : Prop :=
  ∃ s : ∀ i, Γ(X, L.U i), Glues L (-1) s ∧ ∃ i, s i ≠ 0

/-- The affine nonvanishing opens of positive powers form a basis. -/
def Ample (L : Line X) : Prop :=
  ∀ (V : X.Opens) (x : X), x ∈ V →
    ∃ (n : ℕ) (_ : 0 < n) (s : ∀ i, Γ(X, L.U i)), Glues L n s ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ V ∧
        ∀ i, W ⊓ L.U i = X.basicOpen (s i)

variable (X)

/-- The canonical map from the fraction field of global functions to K(X)
is surjective, expressed by clearing one denominator. -/
def GlobalFractions : Prop :=
  ∀ a : X.functionField, ∃ b : X.functionField,
    b ≠ 0 ∧ RegularOn X ⊤ b ∧ RegularOn X ⊤ (a * b)

theorem main :
    ∀ (Y : Scheme) [IsIntegral Y] [CompactSpace Y], (∃ L : Line Y, Ample L) →
    (Ample (unitLine Y) ↔ Y.IsQuasiAffine) ∧
    ((∃ L : Line Y, Ample L ∧ HasDual L) ↔ GlobalFractions Y) ∧
    ((∃ L : Line Y, Ample L ∧ ¬ HasDual L) ↔ ¬ GlobalFractions Y) ∧
    ((∀ L : Line Y, Ample L → ¬ HasDual L) ↔ ¬ GlobalFractions Y) ∧
    (GlobalFractions Y → ∀ L : Line Y, HasDual L) := by sorry

end OMA.S_mo_292414_c2
