-- corrects: oeis-a397443
import Mathlib

/-!
本题来自 Alain Rocchelli 的 OEIS A397443（https://oeis.org/A397443）。
原条目的 PARI 程序以 Ramanujan–Soldner 常数（A070769）为积分下限。
这里对每个固定的 c > 1 证明结论。用 n / log n 归一化误差，保留含 A 的项。
-/
namespace OMA.S_oeis_a397443_c2
open Finset Filter
open scoped Topology
noncomputable section

def count (c x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊Real.log x / Real.log c⌋₊,
    (ArithmeticFunction.moebius m : ℝ) / m *
      ∫ t in c..x ^ ((m : ℝ)⁻¹), (Real.log t)⁻¹

def source (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ ⌊count c k⌋ = (n : ℤ)}

def expansion (A : ℝ) (n : ℕ) : ℝ :=
  n * (Real.log n + Real.log (Real.log n) - 1 + (Real.log (Real.log n) - A) / Real.log n)

theorem main : ∀ c : ℝ, 1 < c →
    (∀ᶠ n : ℕ in atTop, IsLeast {k : ℕ | 2 ≤ k ∧ ⌊count c k⌋ = (n : ℤ)} (source c n)) ∧
    ∀ A : ℝ, (Tendsto (fun n : ℕ => ((source c n : ℝ) - expansion A n) /
      ((n : ℝ) / Real.log n)) atTop (𝓝 0) ↔ A = 2) := by sorry

end
end OMA.S_oeis_a397443_c2
