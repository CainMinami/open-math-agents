-- corrects: mo-129288
import Mathlib

/-!
A finite transfer theorem for MathOverflow 129288. Work with representatives
nonzero on a tail. Comparability means that in at least one direction the ratio
has a finite limit. Linear relations are over real constants, on a common tail.
They concern the representatives as germs since asymptotic equivalence alone
does not define addition.

Ordinary formal power series are Puiseux series with nonnegative integral
exponents. The witness d gives the least exponent, so the source valuation
is -(d : ℝ). This realizes the entire order and linear dependence data of
the given family, without asserting multiplicative transfer.
-/
namespace OMA.S_mo_129288_c2
open Filter
open scoped Topology

theorem main : ∀ (ι : Type) [Fintype ι] (x : ι → ℕ → ℝ),
    (∀ i, ∀ᶠ n in atTop, x i n ≠ 0) →
    (∀ i j, (∃ c : ℝ, Tendsto (fun n => x i n / x j n) atTop (𝓝 c)) ∨
            (∃ c : ℝ, Tendsto (fun n => x j n / x i n) atTop (𝓝 c))) →
    ∃ (p : ι → PowerSeries ℝ) (d : ι → ℕ),
      (∀ i, PowerSeries.coeff (d i) (p i) ≠ 0 ∧
        ∀ k < d i, PowerSeries.coeff k (p i) = 0) ∧
      (∀ i j, (d i = d j ↔ ∃ c : ℝ, c ≠ 0 ∧
          Tendsto (fun n => x i n / x j n) atTop (𝓝 c)) ∧
        (d j < d i ↔ Tendsto (fun n => x i n / x j n) atTop (𝓝 0))) ∧
      (∀ a : ι → ℝ, (∑ i, a i • p i) = 0 ↔
        ∀ᶠ n in atTop, (∑ i, a i * x i n) = 0) := by sorry

end OMA.S_mo_129288_c2
