-- corrects: oeis-a142243
import Mathlib

/-!
OEIS A142243 (https://oeis.org/A142243), R. J. Mathar 的行和递推。
保留从 0 开始的行号。原式的系数参数 n 对应最高行 n+1，
故首个四行窗口为第 0 至 3 行，参数从 2 开始。
令 j = m-k，由二项式对称性，原三角形第 m 行的第 k 项为
C(2m,m+j) C(2j,j)。下式按此逆序求和。
-/
namespace OMA.S_oeis_a142243_c2

def term (m j : ℕ) : ℤ := ((2*m).choose (m+j) : ℤ) * ((2*j).choose j : ℤ)

def s (m : ℕ) : ℤ := ∑ j ∈ Finset.range (m+1), term m j

theorem main : ∀ n : ℕ, 2 ≤ n →
    2*((n : ℤ)+1)*(2*n+1)*s (n+1)
    + (-81*(n : ℤ)^2+19*n-8)*s n
    + 10*(51*(n : ℤ)^2-77*n+30)*s (n-1)
    - 500*((n : ℤ)-1)*(2*n-3)*s (n-2) = 0 := by sorry

end OMA.S_oeis_a142243_c2
