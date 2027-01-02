-- corrects: mo-379804
import Mathlib

/-!
# Lineage 半环中的 ∪*

原帖 https://mathoverflow.net/questions/379804/union-star-symbol-in-set-theory
问的是 Val Tannen 的《Provenance for Database Transformations》第 24 页。
第 17 页给出顺序 (K, +, ·, 0, 1)，因此第 24 页的 ∪* 位于乘法的位置。
第 20、24、25 页用同一行 (d,e) 展示了三次推导、贡献符号集和见证族。
第 31 页给出 Why(X) 到 Lin(X) 的满同态。
https://www.cis.upenn.edu/~val/EDBTkeynoteLausanne.pdf#page=24

第 23 页所引 T. J. Green, Containment of Conjunctive Queries on Annotated
Relations (ICDT 2009)，定义 3.4、3.6 及其后对 flattening 的说明区分了两层运算。
https://www.cs.ucdavis.edu/~green/papers/icdt2009_containment.pdf#page=5
Bourgaux、Ozaki 与 Peñaloza 也显式写出了 ∪* 的运算表。
https://arxiv.org/pdf/2310.16472#page=13

这里按语义区分两个常元。无见证是零元 none，唯一的空见证给出幺元 some ∅。
讲稿第 24 页把这两个位置依次写作 ∅ 和 ∅*，后一篇文献的星号位置相反。
下面以见证的联合使用刻画 ∪*，并验证它在两个有见证的输入上取普通并集，
任一输入无见证时结果也无见证。
-/

namespace OMA.S_mo_379804_c2

abbrev Lin (X : Type) := Option (Set X)

/-- 有见证时收集所有贡献符号，保留无见证与贡献集为空的区别。 -/
noncomputable def lineage {X : Type} (W : Set (Set X)) : Lin X := by
  classical
  exact if W.Nonempty then some (⋃₀ W) else none

/-- Why(X) 中一次联合推导从两侧各取一个见证。 -/
def jointWitnesses {X : Type} (W V : Set (Set X)) : Set (Set X) :=
  {C | ∃ A ∈ W, ∃ B ∈ V, C = A ∪ B}

theorem main : ∀ X : Type, ∃ S : CommSemiring (Lin X),
    S.zero = none ∧ S.one = some ∅ ∧
    (∀ A B : Set X, S.add (some A) (some B) = some (A ∪ B)) ∧
    Function.Surjective (lineage (X := X)) ∧
    lineage (∅ : Set (Set X)) = S.zero ∧ lineage {∅} = S.one ∧
    (∀ W V : Set (Set X), lineage (W ∪ V) = S.add (lineage W) (lineage V)) ∧
    (∀ unionStar : Lin X → Lin X → Lin X,
      (∀ W V : Set (Set X),
        lineage (jointWitnesses W V) = unionStar (lineage W) (lineage V)) ↔
      unionStar = S.mul) ∧
    (∀ A B : Set X, S.mul (some A) (some B) = some (A ∪ B)) ∧
    (∀ L : Lin X, S.mul none L = none ∧ S.mul L none = none) ∧
    (∀ r s : X,
      S.add (S.add (S.mul (some {r}) (some {r})) (S.mul (some {r}) (some {s})))
        (S.mul (some {r}) (some {r})) = some {r, s}) := by sorry

end OMA.S_mo_379804_c2
