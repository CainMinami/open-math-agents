-- corrects: mo-141142
import Mathlib

/-!
# 边传递一致超图的完美匹配计数与最小删边数

原题 https://mathoverflow.net/questions/141142 征询相关结果，未指定单一猜想。
两个经典特例说明存在性问题的范围。

* 完全 k 一致超图是边传递的。若 k 整除顶点数，Baranyai 定理给出整个边集的
  完美匹配分解。参见 Z. Baranyai, On the factorization of the complete uniform
  hypergraph (1975)。
* 在有限群的三个不交副本上取边 (x,y,xy)。变换 (x,y,z) ↦ (ax,yb,azb)
  给出边传递性。完美匹配恰为乘法表的横截，Hall–Paige 定理判定其存在当且仅当
  Sylow 2 子群平凡或非循环。参见 https://mathworld.wolfram.com/Hall-PaigeTheorem.html 。

下面给出适用于所有有限非空边传递 k 一致超图的一般结果。取任意一条边 e，
只对 e 外的顶点做容斥，用避开指定点集的边数计算一个整数 t。
容斥方法的背景见 A. Björklund, Exact Covers via Determinants, arXiv:0910.0460。
t 同时是每条边所在的完美匹配数，总数等于任意顶点的度乘以 t。
若 t 为正，则超图正则，破坏全部完美匹配恰需删除一个顶点的度数那么多条边。
每个顶点的星都是最小阻断集，且最小阻断集恰好与每个完美匹配交于一条边。
-/

namespace OMA.S_mo_141142_c2

open Finset

def EdgeTransitive {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∃ σ : Equiv.Perm (Fin n),
    σ.finsetCongr.finsetCongr H = H ∧ σ.finsetCongr e = f

def starAt {n : ℕ} (H : Finset (Finset (Fin n))) (v : Fin n) :=
  H.filter fun e => v ∈ e

/-- 每个顶点恰被一条所选边覆盖。 -/
def perfectMatchings {n : ℕ} (H : Finset (Finset (Fin n))) :=
  H.powerset.filter fun M => ∀ v : Fin n, (starAt M v).card = 1

def completionSum {n : ℕ} (H : Finset (Finset (Fin n))) (k : ℕ) (e : Finset (Fin n)) : ℤ :=
  if k ∣ n then
    ∑ X ∈ (eᶜ).powerset, (-1 : ℤ) ^ X.card *
      (((H.erase e).filter fun f => Disjoint X f).card.choose (n / k - 1) : ℤ)
  else 0

theorem main : ∀ (n k : ℕ), 0 < k → ∀ H : Finset (Finset (Fin n)),
    (∀ f ∈ H, f.card = k) → EdgeTransitive H → ∀ e ∈ H,
    let t := completionSum H k e
    let P := perfectMatchings H
    (P.Nonempty ↔ 0 < t) ∧
    (∀ f ∈ H, ((P.filter fun M => f ∈ M).card : ℤ) = t) ∧
    (∀ v : Fin n, (P.card : ℤ) = (starAt H v).card * t) ∧
    (P.Nonempty → ∃ d : ℕ, 0 < d ∧
      (∀ v : Fin n, (starAt H v).card = d ∧
        ¬ (perfectMatchings (H \ starAt H v)).Nonempty) ∧
      (∀ F ⊆ H, ¬ (perfectMatchings (H \ F)).Nonempty →
        d ≤ F.card ∧ (F.card = d ↔ ∀ M ∈ P, (F ∩ M).card = 1))) := by
  sorry

end OMA.S_mo_141142_c2
