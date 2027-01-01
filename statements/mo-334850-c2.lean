-- corrects: mo-334850
import Mathlib

/-!
# Complementary Bell numbers on the progression 24i + 14

MathOverflow 334850 asks for a refinement of the congruence at the unique
maximizer. The extra bit is uniform even away from the maximizer.
-/
namespace OMA.S_mo_334850_c2

def Bpm (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (Nat.stirlingSecond n k : ℤ)

/-- Strict comparison of 2-adic orders, with the order of zero taken as infinity. -/
def LowerOrder (a b : ℤ) : Prop :=
  ∃ e : ℕ, (2 : ℤ)^e ∣ b ∧ ¬ (2 : ℤ)^e ∣ a

theorem main : ∀ m : ℕ, 0 < m →
    (∃ y ∈ Finset.Icc 1 (2 ^ m - 1),
      (∀ i ∈ Finset.Icc 1 (2 ^ m - 1), i ≠ y →
        LowerOrder (Bpm (24 * i + 14)) (Bpm (24 * y + 14))) ∧
      Bpm (24 * 2 ^ m + 24 * y + 14) ≡ Bpm (24 * y + 14) + 2 ^ (m + 5)
        [ZMOD 2 ^ (m + 6)]) ∧
    (∀ i : ℕ, Bpm (24 * 2 ^ m + 24 * i + 14) ≡
      Bpm (24 * i + 14) + 3 * 2 ^ (m + 5) [ZMOD 2 ^ (m + 7)]) := by
  sorry

end OMA.S_mo_334850_c2
