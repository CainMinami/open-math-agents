-- corrects: oeis-a221078
import Mathlib

/-!
# OEIS A221078

Peter Bala 的猜想见 https://oeis.org/A221078 。纯周期从 n = 1 开始，
周期取最小正周期。原猜想量化所有素数，包括 2。
-/

namespace OMA.S_oeis_a221078_c2

/-- tan(x)^m 在零点的 n 阶导数。由 (tan x)' = 1 + tan(x)^2
得到递推，m = 0 时常数的正阶导数由因子 m 消去。 -/
def coeff : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => m * (coeff n (m - 1) + coeff n (m + 1))

/-- ∑ₘ tan(m x)^m 的指数生成函数系数。变量缩放给出 m^n，
而 m > n 的项在零点的 n 阶导数为零。 -/
def a (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), m ^ n * coeff n m

def periods (p : ℕ) : Set ℕ :=
  {t | 0 < t ∧ ∀ n : ℕ, 1 ≤ n → a (n + t) % p = a n % p}

theorem main :
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, IsLeast (periods p) t ∧
      (p % 4 = 1 → t = p - 1) ∧
      (p % 4 = 3 → t = 2 * (p - 1)) := by sorry

end OMA.S_oeis_a221078_c2
