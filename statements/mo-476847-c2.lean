-- corrects: mo-476847
import Mathlib

/-!
# 固定均值差时 Bernoulli 乘积测度的最小 ℓ¹ 距离

原题 https://mathoverflow.net/questions/476847 （Aryeh Kontorovich）
等号条件参照 Christopher D. Long, The exact Poisson–binomial comparison in every dimension.

用成功坐标的集合表示一个二元向量。所有偶数维都断言对称点达到全局最小值。
正间距且维数至少四时最优解唯一。零间距时每个可行对都满足 p = q。
二维的最小距离为 ℓ，另给出判定全部并列解的充要条件。
-/

namespace OMA.S_mo_476847_c2

open Finset

noncomputable def mass {n : ℕ} (p : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  (∏ i ∈ A, p i) * ∏ i ∈ univ \ A, (1 - p i)

noncomputable def distance {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ A ∈ (univ : Finset (Fin n)).powerset, |mass p A - mass q A|

def feasible {n : ℕ} (ℓ : ℝ) (p q : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ q i ∧ q i ≤ p i ∧ p i ≤ 1) ∧ (∑ i, (p i - q i)) = ℓ

theorem main :
    (∀ n : ℕ, Even n → ∀ ℓ : ℝ, ℓ ∈ Set.Icc 0 (n : ℝ) →
      let p₀ : Fin n → ℝ := fun _ => (1 + ℓ / n) / 2
      let q₀ : Fin n → ℝ := fun _ => (1 - ℓ / n) / 2
      feasible ℓ p₀ q₀ ∧
        ∀ p q : Fin n → ℝ, feasible ℓ p q →
          distance p₀ q₀ ≤ distance p q ∧
          (4 ≤ n → 0 < ℓ → distance p q = distance p₀ q₀ → p = p₀ ∧ q = q₀)) ∧
    (∀ (ℓ : ℝ) (p q : Fin 2 → ℝ), feasible ℓ p q →
      (distance p q = ℓ ↔
        p 0 - q 0 = ℓ / 2 ∧ p 1 - q 1 = ℓ / 2 ∧ p 0 * p 1 - q 0 * q 1 = ℓ / 2)) := by
  sorry

end OMA.S_mo_476847_c2
