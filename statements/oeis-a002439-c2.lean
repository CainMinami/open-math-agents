-- corrects: oeis-a002439
import Mathlib

/-!
# Glaisher T 数的同余猜想

来源 https://oeis.org/A002439 ，Peter Bala 于 2021 年 12 月 18 日的完整评论。
依次陈述第 1、2 组猜想、所有平移的指数级数整性及第 3 至 6 组猜想。

采用该条目中 Bill Gosper 的 Euler 多项式公式，序号从 0 开始。
令 d = 2n+1，则 a(n) = (-1)^(n+1) 6^d E_d(1/6) / 2。
为核对原生成函数，6^d E_d(1/6) / 2 的指数生成函数为
exp(t)/(1+exp(6t))，奇部为 -sinh(2t)/(2 cosh(3t))。
故乘以上述交替符号后，正好得到 sin(2x)/(2 cos(3x)) 的奇次指数生成系数。
由 E_d(t)+E_d(t+1)=2t^d，在次数至多 d 的多项式上将
(2+Δ)⁻¹ 展开为有限几何级数，得到下列有限求和公式。
第 6 组取 m > 1 使 v_p(m-1) 有限，m = 1 时两边相等。
-/

namespace OMA.S_oeis_a002439_c2

/-- 2^d 6^d E_d(x+1/6)，其中 Δ 是步长为 1 的前向差分。 -/
def scaled (d : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℤ)^j * 2^(d-j) *
    ((fwdDiff (1 : ℤ))^[j] (fun t : ℤ => (6*t+1)^d)) x

noncomputable def a (n : ℕ) : ℚ :=
  (-1 : ℚ)^(n+1) * (scaled (2*n+1) 0 : ℚ) / 2^(2*n+2)

/-- 差是模数的整数倍。 -/
def congruent (k : ℕ) (x y : ℚ) : Prop := ∃ z : ℤ, x - y = (k : ℚ) * z

/-- exp(∑_{n≥1} a(n+i) X^n/n)。 -/
noncomputable def shiftedExp (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.mk (fun n => if n = 0 then 0 else a (n+i) / (n : ℚ)))
    (PowerSeries.exp ℚ)

theorem main :
    (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      congruent k (a (n + Nat.totient k)) (a n)) ∧
    (∀ i p n k : ℕ, p.Prime → 0 < n → 0 < k →
      congruent (p^k) (a (n*p^k+i)) (a (n*p^(k-1)+i))) ∧
    (∀ i n : ℕ, ∃ z : ℤ, PowerSeries.coeff n (shiftedExp i) = (z : ℚ)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      congruent (2^(2*padicValNat 2 m+7)) (a (m*n)) (a m ^ n) ∧
      congruent (3^(2*padicValNat 3 m+2)) (a (m*n)) (a m ^ n)) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      congruent (2^(padicValNat 2 m+7)) (a (2*m*n)) (a n ^ (2*m)) ∧
      congruent (2^(padicValNat 2 m+7)) (a ((2*m+1)*n)) (a n ^ (2*m+1))) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      congruent (3^(padicValNat 3 m+2)) (a (3*m*n)) (a n ^ (3*m)) ∧
      congruent (3^(padicValNat 3 m+2)) (a ((3*m+1)*n)) (a n ^ (3*m+1)) ∧
      congruent (3^2) (a ((3*m+2)*n)) (a n ^ (3*m+2))) ∧
    (∀ p m n : ℕ, p.Prime → 5 ≤ p → 1 < m → 0 < n →
      congruent (p^(padicValNat p (m-1)+1))
        (a ((p-1)/2*n*m)) (a ((p-1)/2*n) ^ m)) := by sorry

end OMA.S_oeis_a002439_c2
