-- corrects: mo-115069
import Mathlib

/-!
# 有限全集上的三瓣向日葵界

https://mathoverflow.net/questions/115069

原帖明确接受有限版本。对任意大小不超过 u 的全集，给出两种同时成立的界。
第一种是 Naslund–Sawin 多项式方法给出的低次单项式计数界
（见 Upper bounds for sunflower-free sets, arXiv:1606.09575），这里用实数平方和改进系数。
第二种按原帖的形式取最小正整数底数 c u，使阈值为 (c u)^s。
给出其显式上界，并证明该序列收敛当且仅当三瓣情形有与全集无关的统一底数。
-/

namespace OMA.S_mo_115069_c2

def HasThree {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

def BaseAt (u b : ℕ) : Prop :=
  ∀ (α : Type) [DecidableEq α] (U : Finset α), U.card ≤ u →
    ∀ (s : ℕ) (F : Finset (Finset α)), (∀ A ∈ F, A ⊆ U ∧ A.card = s) →
      b ^ s < F.card → HasThree F

open Filter Topology

theorem main :
    (∀ (α : Type) [DecidableEq α] (U : Finset α) (s : ℕ) (F : Finset (Finset α)),
      (∀ A ∈ F, A ⊆ U ∧ A.card = s) →
      2 * (∑ j ∈ Finset.range (U.card / 3 + 1), U.card.choose j) < F.card →
      HasThree F) ∧
    ∃ c : ℕ → ℕ, Monotone c ∧
      (∀ u, IsLeast {b : ℕ | 1 ≤ b ∧ BaseAt u b} (c u) ∧ c u ≤ 2 * (u.sqrt + 1)) ∧
      ((∃ L : ℝ, Tendsto (fun u => (c u : ℝ)) atTop (𝓝 L)) ↔
        ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [DecidableEq α] (s : ℕ) (F : Finset (Finset α)),
          (∀ A ∈ F, A.card = s) → b ^ s < F.card → HasThree F) := by
  sorry

end OMA.S_mo_115069_c2
