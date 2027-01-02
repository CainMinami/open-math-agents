-- corrects: oeis-a247031
import Mathlib

namespace OMA.S_oeis_a247031_c2
open PowerSeries

noncomputable def kernel (m : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range (m + 2), C ((Nat.choose (m + 1) k : ℤ) ^ 3) * (-X) ^ k

/-- The coefficient of degree d in the defining sum for A247031. -/
noncomputable def transform (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (d + 1), a m * coeff (d - m) (kernel m ^ 3)

noncomputable def a (d : ℕ) : ℤ :=
  (if d = 0 then 1 else 0) -
    ∑ m ∈ Finset.range d, (if _h : m < d then a m else 0) * coeff (d - m) (kernel m ^ 3)
termination_by d
decreasing_by assumption

noncomputable def generates (f : ℕ → ℤ) : Prop :=
  ∀ d, transform f d = if d = 0 then 1 else 0

/-- A245658 is defined by requiring its convolution cube to generate A247031. -/
noncomputable def isA245658 (B : PowerSeries ℤ) : Prop :=
  generates (fun d => coeff d (B ^ 3))

theorem main :
    (∀ f, generates f ↔ f = a) ∧
    (∀ d, ¬ 3 ∣ d → a d ≡ 0 [ZMOD 3]) ∧
    ∀ B, isA245658 B → ∀ n : ℕ,
      a (3 * n) ≡ 2 [ZMOD 3] ↔ coeff n B ≡ 2 [ZMOD 3] := by sorry

end OMA.S_oeis_a247031_c2
