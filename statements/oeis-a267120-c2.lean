-- corrects: oeis-a267120
import Mathlib

/-!
OEIS A267120 的一般猜想。令 N = n + ⌊m/2⌋，则 2N+1 = 2n+m+1-(m mod 2)。
用 q-Pascal 递推定义高斯多项式。归一化的第一类 Chebyshev 多项式
D_k(x) = 2 T_k(x/2) 满足 D₀ = 2，D₁ = x，D_{k+2} = x D_{k+1} - D_k。
取 t^m 的系数等价于在零点取 m 阶导数再除以 m!。
-/
namespace OMA.S_oeis_a267120_c2

open Polynomial

noncomputable def gauss : ℕ → ℕ → ℚ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, m + 1 => gauss N m + X ^ (m + 1) * gauss N (m + 1)

noncomputable def D : ℕ → ℚ[X]
  | 0 => 2
  | 1 => X
  | k + 2 => X * D (k + 1) - D k

noncomputable def row (m n : ℕ) : ℚ[X] :=
  ((1 + X) * ∏ k ∈ Finset.range (n + m / 2),
    (1 + X ^ 2 + X * C (D (k + 1))) : Polynomial ℚ[X]).coeff m

def g (m n : ℕ) : ℕ :=
  if m % 2 = 1 then m * n else (2 * n + 1) * m / 2

theorem main :
    ∀ m n : ℕ, ∑ k ∈ Finset.range (g m n + 1),
      C ((row m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) =
      gauss (2 * (n + m / 2) + 1) m := by sorry

end OMA.S_oeis_a267120_c2
