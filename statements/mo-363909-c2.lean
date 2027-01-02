-- corrects: mo-363909
import Mathlib

/-!
# 秩二交换子与不变子空间
原题 https://mathoverflow.net/questions/363909

这里给出原帖两问的数学答案。存在同一个算子 T，使任何非零紧算子与它的
交换子的像都不包含在一条直线中。对每个秩一 K，交换子恰有秩二，而且可以
选取与 T 交换的 L 使 LK 有非零不动点。对所有这样的选择，原帖关于 A 的
各条性质同时成立，T 却没有非平凡闭不变子空间，故这些性质不能导出矛盾。
连续线性泛函 f 对应原帖的内积泛函，K x = f x • u。

参考文献
* H. W. Kim, C. Pearcy, A. L. Shields, Rank-one commutators and hyperinvariant
  subspaces, Michigan Math. J. 22 (1975), 193–194.
* Claude (Anthropic), A counterexample to the invariant subspace problem on ℓ²,
  Theorem 1.1, https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces
  提供本反例所用的 T。以下结论还要求验证交换子和 A 的全部性质。
-/

namespace OMA.S_mo_363909_c2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def NoInvariant (T : H →L[ℂ] H) : Prop :=
  ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

def RankTwo (R : H →L[ℂ] H) : Prop :=
  FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range R.toLinearMap) = 2

def Configuration (T S : H →L[ℂ] H) (g : H) : Prop :=
  let R := T * S - S * T
  let A := (LinearMap.range S.toLinearMap).comap (T * S).toLinearMap
  LinearMap.ker S.toLinearMap = ℂ ∙ g ∧ S (T g) ≠ 0 ∧
  RankTwo R ∧ ¬ LinearMap.range R.toLinearMap ≤ LinearMap.range S.toLinearMap ∧
  A.map R.toLinearMap = ℂ ∙ S (T g) ∧
  IsClosed (A : Set H) ∧ ¬ FiniteDimensional ℂ A ∧
  (∃ b : Set H, b.Infinite ∧ (∀ x ∈ b, x ∉ A) ∧ LinearIndependent ℂ ((↑) : b → H)) ∧
  ∀ v ∉ A, ∀ w ∉ A, ∃! c : ℂ, v - c • w ∈ A

theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, NoInvariant T ∧
        (∀ K : H →L[ℂ] H, K ≠ 0 → IsCompactOperator K →
          ¬ ∃ z : H, LinearMap.range (T * K - K * T).toLinearMap ≤ ℂ ∙ z) ∧
        ∀ (u : H) (f : H →L[ℂ] ℂ), u ≠ 0 → f ≠ 0 →
          let K := f.smulRight u
          K ≠ 0 ∧ IsCompactOperator K ∧ RankTwo (T * K - K * T) ∧
          (∃ (L : H →L[ℂ] H) (g : H), Commute L T ∧ g ≠ 0 ∧ L (K g) = g) ∧
          ∀ (L : H →L[ℂ] H) (g : H), Commute L T → g ≠ 0 → L (K g) = g →
            Configuration T (1 - L * K) g := by
  sorry

end OMA.S_mo_363909_c2
