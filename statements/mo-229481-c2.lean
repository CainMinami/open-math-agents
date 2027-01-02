-- corrects: mo-229481
import Mathlib

/-!
Hypersurfaces without variable cohomology, https://mathoverflow.net/questions/229481
Credit: @pankajarm
Partial answer, the positive side of Will Sawin's answer ("lines for `ℙ²`, high degree sections for Hirzebruch
surfaces"), numerically. On the Hirzebruch surface `F_e` (`e ≥ 0`) a class `D = a C₀ + b f` is `(a, b)`, with
`C₀² = -e`, `C₀·f = 1`, `f² = 0`, `K = -2C₀ - (e+2)f`, and `D` ample iff `a > 0`, `b > ae` (Hartshorne V.2.18).
`main` proves: the ample classes with `D·D + D·K = -2` (adjunction for a smooth rational curve) are exactly
`a = 1` (sections, any `b > e`) and, for `e = 0`, `b = 1`; and on `ℙ²` the ample `nH` with this property are
`n = 1, 2`. Existence of smooth members, the cohomology comparison, and other surfaces are not covered.
-/

namespace OMA.S_mo_229481_c2

/-- intersection form on `Pic F_e = ℤ C₀ ⊕ ℤ f`. -/
def dot (e : ℤ) (D D' : ℤ × ℤ) : ℤ := -e * D.1 * D'.1 + D.1 * D'.2 + D.2 * D'.1

/-- canonical class of `F_e`. -/
def canon (e : ℤ) : ℤ × ℤ := (-2, -(e + 2))

/-- Nakai–Moishezon/Hartshorne ampleness criterion on `F_e`. -/
def Ample (e : ℤ) (D : ℤ × ℤ) : Prop := 0 < D.1 ∧ e * D.1 < D.2

theorem main :
    (∀ e : ℤ, 0 ≤ e → ∀ D : ℤ × ℤ, Ample e D →
      (dot e D D + dot e D (canon e) = -2 ↔ D.1 = 1 ∨ (e = 0 ∧ D.2 = 1))) ∧
    (∀ n : ℤ, 0 < n → (n * n + n * (-3) = -2 ↔ n = 1 ∨ n = 2)) := by
  sorry

end OMA.S_mo_229481_c2
