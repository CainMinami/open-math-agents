-- corrects: mo-141003
import Mathlib

/-!
square-tiled surfaces and the Euler phi function, https://mathoverflow.net/questions/141003
Credit: @pankajarm
Background result on the product `∏_{p | d} (1 - 1/p²)` in the quoted counts of primitive square-tiled surfaces: it
identifies the product as a count of primitive vectors modulo `d`. This is in line with the asker's guess that the product
comes from the primitivity condition, but it does not prove that guess for surfaces. For `d ≥ 1` let `P d` be the number of primitive vectors of `(ℤ/d)²`, the pairs whose entries generate the unit ideal. Then
(1) `∑_{e | d} P e = d²`; (2) `P d = d² ∏_{p | d} (1 - 1/p²)`; (3) `SL₂(ℤ/d)` has `d · P d` elements, which is
`d³ ∏_{p | d} (1 - 1/p²)`; (4) so the two quoted expressions equal `(d-1)/3 · |SL₂(ℤ/d)|` and `3(d-2)/8 · P d`.
No surface is counted here: that these expressions are the numbers of primitive surfaces (Eskin, Masur, Schmoll) is
neither assumed nor proved.
-/

namespace OMA.S_mo_141003_c2

/-- The number of primitive vectors of `(ℤ/d)²`: pairs `(a, b)` with `u a + w b = 1` for some `u`, `w`. -/
noncomputable def P (d : ℕ) : ℕ := Nat.card {v : ZMod d × ZMod d // IsCoprime v.1 v.2}

/-- `∏_{p | d} (1 - 1/p²)`. -/
def euler (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℚ) ^ 2)

/-- The expression quoted for two cone points of angle `4π`. -/
def N11 (d : ℕ) : ℚ := 1 / 3 * d ^ 3 * (d - 1) * euler d

/-- The expression quoted for one cone point of angle `6π`. -/
def N2 (d : ℕ) : ℚ := 3 / 8 * d ^ 2 * (d - 2) * euler d

theorem main : ∀ d : ℕ, 0 < d →
    ∑ e ∈ d.divisors, P e = d ^ 2 ∧
    (P d : ℚ) = d ^ 2 * euler d ∧
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) = d * P d ∧
    (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) : ℚ) = d ^ 3 * euler d ∧
    N11 d = (d - 1) / 3 * Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod d)) ∧
    N2 d = 3 * (d - 2) / 8 * P d := by sorry

end OMA.S_mo_141003_c2
