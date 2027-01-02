-- corrects: oeis-a268267
import Mathlib

namespace OMA.S_oeis_a268267_c2
open Complex Filter Topology

/-! OEIS A268267 的条件猜想。orbit n 0 对应 s(1)。
按条目开头的方程，内和的底数依次为 1、2、3。
用 exp (-z * log b) 表示正实底数的 b^(-z)。 -/
noncomputable def term (b z : ℂ) := exp (-z * log b)

noncomputable def orbit (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => (2 * I * Real.pi * n + log (1 / (-1 - term 2 (orbit n m)))) / log 3

def HasPeriodLimit (n p : ℕ) (z : ℕ → ℂ) : Prop :=
  0 < p ∧ Function.Periodic z p ∧
  ∀ j, Tendsto (fun m : ℕ => orbit n (m * p + j)) atTop (𝓝 (z j))

def OrbitPeriod (n p : ℕ) (z : ℕ → ℂ) : Prop :=
  HasPeriodLimit n p z ∧ ∀ q, 0 < q → Function.Periodic z q → p ≤ q

theorem main : ∀ (n p : ℕ) (z : ℕ → ℂ),
    (∀ m, -1 - term 2 (orbit n m) ≠ 0) →
    OrbitPeriod n p z →
    ∑ j ∈ Finset.range p, (1 + term 2 (z j) + term 3 (z j)) = 0 := by sorry

end OMA.S_oeis_a268267_c2
