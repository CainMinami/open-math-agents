-- corrects: mo-369500
import Mathlib

namespace OMA.S_mo_369500_c2

abbrev GLp (p n : ℕ) [Fact p.Prime] :=
  Matrix.GeneralLinearGroup (Fin n) (ZMod p)

variable {p n : ℕ} [Fact p.Prime]

/-- Membership in the standard upper unitriangular group. -/
def Unitriangular (x : GLp p n) : Prop :=
  ∀ i j, j ≤ i → x.val i j = if i = j then 1 else 0

abbrev Elementary (p n : ℕ) [Fact p.Prime] :=
  {A : Subgroup (GLp p n) // Nonempty (A ≃* Multiplicative (ZMod p × ZMod p))}

/-- Subgroups of U counted as embedded subgroups of GL. -/
abbrev LocalE (p n : ℕ) [Fact p.Prime] :=
  {A : Elementary p n // ∀ x ∈ A.val, Unitriangular x}

/-- Count ordered bases in which every element is upper unitriangular. -/
noncomputable def bases (A : Elementary p n) : ℕ :=
  Nat.card {g : GLp p n // ∀ x ∈ A.val, Unitriangular (g⁻¹ * x * g)}

/-- Given the local count, add the sum of the excess weights over local
subgroups. Conversely divide the total number of adapted bases over global
subgroups by the number of bases. Neither direction assumes uniformity. -/
theorem main :
    ∀ (p n : ℕ) [Fact p.Prime],
      letI : Fintype (Elementary p n) := Fintype.ofFinite _
      letI : Fintype (LocalE p n) := Fintype.ofFinite _
      let N := Nat.card (Elementary p n)
      let u := Nat.card (LocalE p n)
      let B := Nat.card (GLp p n)
      (∀ A : Elementary p n, 0 < bases A) ∧
      (N : ℚ) = u + ∑ A : LocalE p n, ((B : ℚ) / bases A.val - 1) ∧
      u = (∑ A : Elementary p n, bases A) / B := by sorry

end OMA.S_mo_369500_c2
