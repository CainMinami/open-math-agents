-- corrects: mo-345970
import Mathlib

namespace OMA.S_mo_345970_c2

/-- The law of op X Y for two independent draws from the same mass function. -/
noncomputable def iidLaw (op : ℤ → ℤ → ℤ) (p : PMF ℤ) : PMF ℤ :=
  p.bind fun x => p.map (op x)

/-- One natural-number parameter suffices for both questions. Every member
has the same infinite support, so there cannot be a separate parameter
coordinate for each atom. Both updates work throughout the family. -/
theorem main :
    ∃ (f : ℕ → PMF ℤ) (θ₁ θ₂ : ℕ → ℕ), ∀ n,
      (∀ x : ℤ, x ∈ (f n).support ↔ 0 ≤ x) ∧
      iidLaw (· + ·) (f n) = f (θ₁ n) ∧
      iidLaw (· * ·) (f n) = f (θ₂ n) := by sorry

end OMA.S_mo_345970_c2
