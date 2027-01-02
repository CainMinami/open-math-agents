-- corrects: mo-440773
import Mathlib

/-!
Discreteness of volumes of boundary-parabolic representations, https://mathoverflow.net/questions/440773
Credit: @pankajarm
`main` treats the figure-eight knot group `Γ = ⟨a, b | w a = b w⟩`, `w = a⁻¹ b a b⁻¹` (Riley's presentation, `a, b`
meridians). It proves that up to conjugation there are at most four representations `Γ → PSL₂(ℂ)` with `ρ(a)`
parabolic or trivial: the trivial one, the one with `a, b ↦ [1,1;0,1]`, and `a ↦ [1,1;0,1], b ↦ [1,0;z,1]` with
`z² - z + 1 = 0`, all of which exist. Hence every conjugation invariant real function of these representations, such as
the volume, takes at most four values on them.
This is a partial answer: it settles finiteness for the figure-eight knot complement only. The volume itself is not
constructed (any conjugation invariant function is allowed), that `Γ` is the knot group is Riley's theorem, and other
cusped manifolds are not covered. The classification is due to Riley.
-/

open Matrix

namespace OMA.S_mo_440773_c2

/-- `PSL₂(ℂ)`. -/
abbrev PSL : Type := ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The class in `PSL₂(ℂ)` of a matrix in `SL₂(ℂ)`. -/
def cls : SpecialLinearGroup (Fin 2) ℂ →* PSL := QuotientGroup.mk' _

/-- The word `w = a⁻¹ b a b⁻¹` in the free group on `a = of 0`, `b = of 1`. -/
def w : FreeGroup (Fin 2) := (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

/-- The figure-eight knot group `⟨a, b | w a = b w⟩`. -/
abbrev Knot : Type := PresentedGroup ({w * FreeGroup.of 0 * (FreeGroup.of 1 * w)⁻¹} : Set (FreeGroup (Fin 2)))

/-- The meridian generator `a`. -/
def a : Knot := PresentedGroup.of 0

/-- The meridian generator `b`. -/
def b : Knot := PresentedGroup.of 1

/-- `ρ` is boundary-parabolic: the meridian `a` goes to the class of a matrix of trace `2` (parabolic or trivial).
The longitude commutes with `a`, so for nontrivial `ρ a` its image is then parabolic or trivial as well. -/
def IsBoundaryParabolic (ρ : Knot →* PSL) : Prop := ∃ M : SpecialLinearGroup (Fin 2) ℂ, M.1.trace = 2 ∧ cls M = ρ a

/-- The matrix `[1,1;0,1]`. -/
def U : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 1; 0, 1], by simp⟩

/-- The matrix `[1,0;z,1]`. -/
def L (z : ℂ) : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 0; z, 1], by simp⟩

/-- The conjugate representation `g ρ g⁻¹`. -/
def conj (g : PSL) (ρ : Knot →* PSL) : Knot →* PSL := (MulAut.conj g).toMonoidHom.comp ρ

theorem main :
    (∀ ρ : Knot →* PSL, IsBoundaryParabolic ρ → ρ = 1 ∨
      ∃ g, conj g ρ a = cls U ∧
        (conj g ρ b = cls U ∨ ∃ z : ℂ, z ^ 2 - z + 1 = 0 ∧ conj g ρ b = cls (L z))) ∧
    (∃ ρ : Knot →* PSL, IsBoundaryParabolic ρ ∧ ρ a = cls U ∧ ρ b = cls U) ∧
    (∀ z : ℂ, z ^ 2 - z + 1 = 0 →
      ∃ ρ : Knot →* PSL, IsBoundaryParabolic ρ ∧ ρ a = cls U ∧ ρ b = cls (L z) ∧ ρ a * ρ b ≠ ρ b * ρ a) ∧
    (∀ vol : (Knot →* PSL) → ℝ, (∀ g ρ, vol (conj g ρ) = vol ρ) →
      {v | ∃ ρ, IsBoundaryParabolic ρ ∧ vol ρ = v}.Finite ∧
      {v | ∃ ρ, IsBoundaryParabolic ρ ∧ vol ρ = v}.ncard ≤ 4) := by sorry

end OMA.S_mo_440773_c2
