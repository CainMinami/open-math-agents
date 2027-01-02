-- corrects: mo-247123
import Mathlib

/-!
https://mathoverflow.net/questions/247123

Use the classical two-variable Jack formula in Gegenbauer normalization.
The one-row generating function is ((1-ut)(1-vt))^(-1/α).
The determinant shift gives shape (k+d,k). Relative to monic P the
scalar is (1/α)_d / d!, independent of k. Pair every such partition
with (k+d+2,k+d) at reciprocal parameter. The free parameter t marks
the row difference. All shapes containing (2,2) occur when k ≥ 2.
-/
namespace OMA.S_mo_247123_c2
noncomputable section

def jack (α : ℝ) (k d : ℕ) (u v : ℝ) : ℝ :=
  (u*v)^k * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
    (Ring.multichoose α⁻¹ ij.1 * u^ij.1) * (Ring.multichoose α⁻¹ ij.2 * v^ij.2)

theorem main : ∀ α t x z y w : ℝ, 0 < α → 0 < t →
    0 < x → 0 < z → 0 < y → 0 < w →
    x*z*(y*w) < 1 → x*(t*(y*w)) < 1 → z*(t*(y*w)) < 1 →
    HasSum (fun p : ℕ × ℕ => t^p.2 * jack α p.1 p.2 x z *
      jack α⁻¹ (p.1+p.2) 2 y w)
      ((1-x*z*(y*w))⁻¹ *
        ((1 / (1-x*(t*(y*w)))^α⁻¹) * (1 / (1-z*(t*(y*w)))^α⁻¹)) *
        jack α⁻¹ 0 2 y w) ∧
    ∀ k d : ℕ, 0 < t^d * jack α k d x z * jack α⁻¹ (k+d) 2 y w := by sorry

end
end OMA.S_mo_247123_c2
