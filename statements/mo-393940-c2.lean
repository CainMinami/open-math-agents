-- corrects: mo-393940
import Mathlib

/-!
MathOverflow 393940 asks which density principle permits passage from compactly
supported distributions to tempered distributions. Mathlib equips the latter
with the weak-star topology (pointwise on Schwartz tests). The extension below
requires closedness in this topology. It does not assert that the illustrative
wave-front or singular-support estimates are themselves closed conditions.
-/
namespace OMA.S_mo_393940_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distribution vanishes on all smooth compactly supported tests off K. -/
def CompactlySupported (u : TemperedDistribution E ℂ) : Prop :=
  ∃ K : Set E, IsCompact K ∧
    ∀ φ : SchwartzMap E ℂ, HasCompactSupport φ →
      Disjoint K (tsupport φ) → u φ = 0

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E],
    Dense {u : TemperedDistribution E ℂ | CompactlySupported u} ∧
    ∀ P : TemperedDistribution E ℂ → Prop, IsClosed {u | P u} →
      (∀ u, CompactlySupported u → P u) → ∀ u, P u := by sorry

end OMA.S_mo_393940_c2
