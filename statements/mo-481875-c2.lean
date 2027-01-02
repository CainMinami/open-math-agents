-- corrects: mo-481875
import Mathlib

/-!
Solving the Bring quintic using the Ramanujan g- and G-functions?, https://mathoverflow.net/questions/481875
Credit: @pankajarm
Verifies the elimination the question calls "a routine matter" in Section IV, over ℝ: from the three
equations in (G, g, k) for the quintic x⁵ + 5x − c (resp. x⁵ − 5x − c) one gets the octic
256k⁸ − 512k⁶ + (384 + c⁴)k⁴ − (128 + c⁴)k² + 16 = 0 (resp. the quartic k⁴ + (c/2)²k³ + 2k² − (c/2)²k + 1 = 0).
The modular identities relating G, g, k, the root formulas, and the "why" question are not covered.
The equations are the asker's (Tito Piezas III); the elimination is ours.
-/

namespace OMA.S_mo_481875_c2

theorem main :
    (∀ G g k c : ℝ, G ≠ 0 → k ≠ 0 → k ^ 2 ≠ 1 →
      Real.sqrt 8 * (2 * g ^ 8 - G ^ 8) / G ^ 2 = c →
      (G ^ 8 - g ^ 8) * (G * g) ^ 8 = 1 / 4 →
      4 * G ^ 24 = (k ^ 2 - k ^ 4)⁻¹ →
      256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 = 0) ∧
    (∀ G g k c : ℝ, g ≠ 0 → k ≠ 0 →
      Real.sqrt 8 * (g ^ 8 - 2 * G ^ 8) / g ^ 2 = c →
      (G ^ 8 - g ^ 8) * (G * g) ^ 8 = 1 / 4 →
      2 * g ^ 12 = k⁻¹ - k →
      k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1 = 0) := by sorry

end OMA.S_mo_481875_c2
