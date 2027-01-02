-- corrects: mo-244450
import Mathlib

/-!
# 为什么 Griess 代数的非平凡成分恰有 Monster 群阶最大的三个素因子？

原题 https://mathoverflow.net/questions/244450 给出了群阶的最大素因子、固定直线
与绝对不可约的正交补。这里给出一个更强的唯一性解释。取复化后的作用，保留已知
群阶，但把原题给出的代数维数放宽到上界 2^19，甚至不指定负特征空间的维数。

所用的局部构造数据见 M. Seysen, A computer-friendly construction of the monster,
https://arxiv.org/abs/2002.10921, §§5.3, 9.1–9.3。中心对合 z 的正特征空间来自
24 维空间的对称平方和 Leech 格的短向量对。取正型 extraspecial 群中不含 z 的
一个秩 12 的全奇异子空间的提升 H。由交换子配对非退化，每个非单位 h 与 z*h
共轭。这里把这些已知输入写成假设，结论对具有这些数据的所有作用都成立。
不必预先知道 Monster 的特征标表，也不假设目标维数或其任何素因子。
-/

namespace OMA.S_mo_244450_c2

open Module
open scoped InnerProductSpace

theorem main :
    ∀ (G : Type) [Group G] [Finite G]
      (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
      (ρ : Representation ℂ G B) (e : B) (z : G) (H : Subgroup G),
      Nat.card G = 808017424794512875886459904961710757005754368000000000 →
      e ≠ 0 → (∀ g, ρ g e = e) →
      let W := (ℂ ∙ e)ᗮ
      ∀ hW : ∀ g, W ≤ W.comap (ρ g),
      (ρ.subrepresentation W hW).IsIrreducible →
      finrank ℂ B ≤ 2 ^ 19 →
      z * z = 1 → z ≠ 1 →
      finrank ℂ (LinearMap.ker (ρ z - 1)) = 24 * 25 / 2 + 196560 / 2 →
      Nat.card H = 2 ^ 12 →
      (∀ h : H, z * (h : G) = (h : G) * z) →
      (∀ h : H, h ≠ 1 → ∃ u : G, u * (h : G) * u⁻¹ = z * (h : G)) →
      let large := (Nat.card G).primeFactors.filter (41 < ·)
      large = {47, 59, 71} ∧
      finrank ℂ W = ∏ p ∈ large, p ∧
      finrank ℂ W = 196883 ∧ finrank ℂ B = 196884 := by sorry

end OMA.S_mo_244450_c2
