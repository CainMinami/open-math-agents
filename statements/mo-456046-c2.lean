-- corrects: mo-456046
import Mathlib

/-!
MathOverflow 456046. Work pointwise on the complexified tangent space V.
The argument applies to arbitrary complex-linear extensions, even without
imposing a real structure. Antipodal points interchange the two summands.
-/
namespace OMA.S_mo_456046_c2

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Split (A : Module.End ℂ V) : Prop :=
  IsCompl (A.eigenspace Complex.I) (A.eigenspace (-Complex.I))

/-- In the I splitting, rotate the two coordinates in opposite directions.
On each J summand this exchanges the J signs and its two diagonals give
vectors in the corresponding opposite K summands. -/
def Incidence (A B C : Module.End ℂ V) : Prop :=
  ∀ t : ℂ, t = Complex.I ∨ t = -Complex.I →
    ∀ u ∈ A.eigenspace Complex.I, ∀ v ∈ A.eigenspace (-Complex.I),
      u + v ∈ B.eigenspace t →
        let w := Complex.I • u + (-Complex.I) • v
        w ∈ B.eigenspace (-t) ∧
        (u + v) + w ∈ C.eigenspace t ∧ (u + v) - w ∈ C.eigenspace (-t)

noncomputable def pencil (A B C : Module.End ℂ V) (a b c : ℝ) : Module.End ℂ V :=
  (a : ℂ) • A + (b : ℂ) • B + (c : ℂ) • C

/-- Positive eigenspaces at distinct sphere points are complementary.
This covers all choices of signs by taking antipodes, including the
six summands of the three coordinate axes. -/
def SphereSplitting (A B C : Module.End ℂ V) : Prop :=
  ∀ a b c : ℝ, a^2 + b^2 + c^2 = 1 →
    (∀ x, pencil A B C a b c (pencil A B C a b c x) = -x) ∧
    Split (pencil A B C a b c) ∧
    ∀ d e f : ℝ, d^2 + e^2 + f^2 = 1 → (a,b,c) ≠ (d,e,f) →
      IsCompl ((pencil A B C a b c).eigenspace Complex.I)
        ((pencil A B C d e f).eigenspace Complex.I)

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (A B C : Module.End ℂ V),
    (∀ x, A (A x) = -x) → (∀ x, B (B x) = -x) → (∀ x, C (C x) = -x) →
    Split A → Split B → Split C →
    (((∀ x, A (B (C x)) = -x) ↔ Incidence A B C) ∧
      ((∀ x, A (B (C x)) = -x) → SphereSplitting A B C)) := by sorry

end OMA.S_mo_456046_c2
