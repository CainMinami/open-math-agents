-- corrects: mo-375789
import Mathlib

/-!
# Macdonald (3.1.7) 的 Iwahori 双陪集指数公式
原题 https://mathoverflow.net/questions/375789

在仿射建筑中取基室的 Iwahori 稳定子 B，室为 G/B，rep 为仿射 Weyl 群代表元。
这里只用 Bruhat 分解的互斥性、秩一抛物子群 B ∪ BsB 的闭性和题中已知的
增长度乘积等式。它们对一般 Coxeter 型也适用。乘积等式只给出中间室的存在性。
-/

namespace OMA.S_mo_375789_c2

variable {G W I : Type} [Group G] [Group W] {M : CoxeterMatrix I}

/-- (B, rep(w)B) 的对角 G 轨道。在第一坐标取 B 时，第二坐标遍历 B rep(w) B / B。 -/
def position (B : Subgroup G) (rep : W → G) (w : W) (x y : G ⧸ B) : Prop :=
  ∃ g : G, x = g • (↑(1 : G) : G ⧸ B) ∧ y = g • (↑(rep w) : G ⧸ B)

abbrev cells (B : Subgroup G) (rep : W → G) (w : W) :=
  {y : G ⧸ B // position B rep w (↑(1 : G)) y}

noncomputable def q (B : Subgroup G) (rep : W → G) (w : W) : ℕ :=
  Nat.card (cells B rep w)

/-- Iwahori 双陪集的结构条件。panel 表示同一面板上两个不同的室互为 s 邻室。 -/
structure IwahoriData (B : Subgroup G) (cs : CoxeterSystem M W) (rep : W → G) : Prop where
  unit_rep : rep 1 = 1
  finite_index : ∀ w, Finite (cells B rep w)
  separate : ∀ {u v x y}, position B rep u x y → position B rep v x y → u = v
  panel : ∀ (i : I) {x y z}, position B rep (cs.simple i) x y →
    position B rep (cs.simple i) x z → y = z ∨ position B rep (cs.simple i) y z
  product : ∀ (i : I) (w : W), cs.length w < cs.length (cs.simple i * w) →
    ∀ x z, position B rep (cs.simple i * w) x z ↔
      ∃ y, position B rep (cs.simple i) x y ∧ position B rep w y z

theorem main :
    ∀ (G W I : Type) [Group G] [Group W] (M : CoxeterMatrix I)
      (cs : CoxeterSystem M W) (B : Subgroup G) (rep : W → G),
      IwahoriData B cs rep →
      (∀ i w, cs.length w < cs.length (cs.simple i * w) →
        q B rep (cs.simple i * w) = q B rep (cs.simple i) * q B rep w) ∧
      (∀ L : List I, cs.IsReduced L →
        q B rep (cs.wordProd L) = (L.map fun i => q B rep (cs.simple i)).prod) := by
  sorry

end OMA.S_mo_375789_c2
