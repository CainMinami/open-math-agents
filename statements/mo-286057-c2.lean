-- corrects: mo-286057
import Mathlib

/-!
MathOverflow 286057, H. A. Helfgott, part (a).
https://mathoverflow.net/questions/286057

第 (a) 问的否定答案。在任意大的顶点集上可用完美匹配构造反例。
从非空有限样本空间 Ω 均匀抽样，π 的取值允许重复。计数等式表示每个
有序单射 k 元组被送到指定元组的概率恰为 1/(|X|)_k。因此对 K = 100
或其他任意固定上限，以及每个正 ε，都满足原题的严格概率界。
每种抽样结果的所有连通分量至多占顶点数的 90%，连通概率也为零。
多次独立抽样的第 (b) 问不在本命题范围内。

交替环切割思路来自 Dev Singh, iis:2611.00536。
-/

namespace OMA.S_mo_286057_c2

open Classical in
theorem main : ∀ K N : ℕ, ∃ (X Ω : Type) (fx : Fintype X) (fo : Fintype Ω)
    (G : SimpleGraph X) (π : Ω → Equiv.Perm X),
    N < Fintype.card X ∧ 0 < Fintype.card Ω ∧
    (∀ x, ∃! y, G.Adj x y) ∧
    (∀ k ≤ K, ∀ a b : Fin k ↪ X,
      Fintype.card Ω = (Fintype.card X).descFactorial k *
        (Finset.univ.filter (fun ω => ∀ i, π ω (a i) = b i)).card) ∧
    ∀ ω (S : Finset X),
      (∀ u ∈ S, ∀ v ∈ S, (G ⊔ G.map (π ω).toEmbedding).Reachable u v) →
      10 * S.card ≤ 9 * Fintype.card X := by sorry

end OMA.S_mo_286057_c2
