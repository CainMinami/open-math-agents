-- corrects: oeis-a002162
import Mathlib

/-!
Peter Bala, OEIS A002162 (2023-10-22), https://oeis.org/A002162.
按自然顺序取前 N 项，首项对应原式中的 n = 1。系数已乘入每项。
-/
namespace OMA.S_oeis_a002162_c2

def P (k n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (2*k+1), ((n : ℚ) + 1 + i)

def C (k : ℕ) : ℚ :=
  ((2*k).factorial : ℚ)^3 / (16^k * (k.factorial : ℚ)^2)

def term (k n : ℕ) : ℚ :=
  C k * (-1)^(n+1+k+1) * ((n : ℚ)+1+k) / P k n ^ 2

open Filter Topology

theorem main : ∀ k : ℕ, ∃ c : ℚ, (k = 0 → c = 0) ∧
    Tendsto (fun N => (c : ℝ) + ∑ n ∈ Finset.range N, (term k n : ℝ))
      atTop (𝓝 (Real.log 2)) := by sorry

end OMA.S_oeis_a002162_c2
