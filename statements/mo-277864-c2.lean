-- corrects: mo-277864
import Mathlib

/-!
MathOverflow 277864. 取原题给出的具体长度区间和等价的正弦商形式。
两个有限优化值分别趋于 0 和 1，且前者有显式上界。无需假设 n 为素数。
-/
namespace OMA.S_mo_277864_c2
open Real Filter Finset
noncomputable section

def lengths (n : ℕ) := Icc ⌈(log n)^2⌉₊ ⌊√(n : ℝ)⌋₊

def modes (n : ℕ) := Ico 1 n

def value (n l k : ℕ) : ℝ :=
  (sin (l * (π * (k / (n : ℝ)))) / sin (π * (k / (n : ℝ)))) ^ 2

def maxMin (n : ℕ) (hl : (lengths n).Nonempty) (hk : (modes n).Nonempty) :=
  (lengths n).sup' hl fun l => (modes n).inf' hk (value n l)

def minMax (n : ℕ) (hl : (lengths n).Nonempty) (hk : (modes n).Nonempty) :=
  (modes n).inf' hk fun k => (lengths n).sup' hl fun l => value n l k

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (hl : (lengths n).Nonempty) (hk : (modes n).Nonempty),
        0 ≤ maxMin n hl hk ∧ maxMin n hl hk ≤ π^2 / n ∧
        maxMin n hl hk < ε ∧ |minMax n hl hk - 1| < ε := by sorry

end
end OMA.S_mo_277864_c2
