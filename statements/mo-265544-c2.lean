-- corrects: mo-265544
import Mathlib

/-!
MathOverflow 265544 问幂剩余图能否系统地给出 Ramsey 下界。
这里考虑素数 p = cd + 1，其中 d 为偶数。用 Hanson–Petridis
的插值方法（arXiv:1905.09134）控制团大小。二次剩余图的两种颜色
都适用这一估计。对高次幂剩余图，用二阶矩估计独立集大小。

二次构造给出 R(4,4) > 17，也给出任意大的 p 和满足 m² ≤ p 的 m，
使得 R(m,m) > p。这些下界不涉及最优性或随机图的对数级团数猜想。

https://mathoverflow.net/questions/265544
-/

namespace OMA.S_mo_265544_c2

/-- 按原题取两个有向模距离中的较小值。 -/
def residueGraph (p c : ℕ) : SimpleGraph (ZMod p) where
  Adj i j := i ≠ j ∧ ∃ x : ZMod p, x ^ c = (↑(min (i - j).val (j - i).val) : ZMod p)
  symm := ⟨by
    rintro i j ⟨h, x, hx⟩
    exact ⟨h.symm, x, by rw [min_comm, hx]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- 用每个 r ≤ n 都存在避开两种禁团的图来表述 R(m,k) > n。 -/
def ramseyGT (m k n : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ n → ∃ G : SimpleGraph (Fin r), G.CliqueFree m ∧ Gᶜ.CliqueFree k

/-- 指定的幂剩余图及其补图分别避开 m 阶和 k 阶团，并给出 Ramsey 下界。 -/
def witnesses (p c m k : ℕ) : Prop :=
  (residueGraph p c).CliqueFree m ∧ (residueGraph p c)ᶜ.CliqueFree k ∧ ramseyGT m k p

theorem main :
    (∀ p c d m k : ℕ, p.Prime → 2 ≤ c → p - 1 = c * d → Even d →
      d < m * (m - 1) → ((c = 2 ∧ d < k * (k - 1)) ∨ p ^ 3 < (d * k) ^ 2) →
      witnesses p c m k) ∧
    witnesses 17 2 4 4 ∧
    (∀ B : ℕ, ∃ p m : ℕ, B < p ∧ p.Prime ∧ p % 4 = 1 ∧ m ^ 2 ≤ p ∧
      witnesses p 2 m m) := by
  sorry

end OMA.S_mo_265544_c2
