-- corrects: mo-451775
import Mathlib

/-!
# 模空间叠中一点的闭包
https://mathoverflow.net/questions/451775 （回答 451843）

用大 étale 站点上的群胚值叠和光滑图册描述问题。只列出代数叠的图册在
证明中所需的性质。对任意族，取其与图册的二纤维积的光滑概形覆盖。
它带有两个拉回族的同构，且覆盖每一对相容的点（Stacks Project 04XH）。
点的相等指在共同扩域上同构。

有限型本身不要求对角拟紧。比如特征零时整数平移作用的商 A¹/ℤ 有稠密
的有理点轨道，轨道在图册中却只含闭点。因此区分稠密的 Q 纤维与真正的
几何泛纤维 Q。后者的精确判据是图册上存在相应特化。若图册在 Q 上的
纤维积有拟紧光滑覆盖（特别地，拟分离情形），则闭包关系已充分。
若特殊点 P 有这样的覆盖，且 P 与 Q 不同，则这样的泛纤维特化排除反向闭包关系。
参见 Stacks Project 02Z7、0GVZ。
-/

namespace OMA.S_mo_451775_c2
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section

variable (k : Type) [Field k]

abbrev B := Spec (CommRingCat.of k)
abbrev Test := Over (B k)
abbrev base : Test k := Over.mk (𝟙 (B k))
abbrev Fibred := Pseudofunctor (LocallyDiscrete (Test k)ᵒᵖ) Cat.{1,1}

variable {k}
abbrev Fam (F : Fibred k) (S : Test k) := F.obj (.mk (op S))

abbrev pull {F : Fibred k} {S T : Test k} (f : T ⟶ S) (b : Fam F S) : Fam F T :=
  (F.map f.op.toLoc).toFunctor.obj b

def Same {F : Fibred k} {S T : Test k} (b : Fam F S) (s : S.left)
    (c : Fam F T) (t : T.left) : Prop :=
  ∃ (L : Type) (_ : Field L) (l : B L ⟶ B k)
    (f : Over.mk l ⟶ S) (g : Over.mk l ⟶ T),
    f.left (IsLocalRing.closedPoint L) = s ∧ g.left (IsLocalRing.closedPoint L) = t ∧
    Nonempty (pull f b ≅ pull g c)

/-- 光滑图册与族的纤维积的一张覆盖，允许覆盖概形不拟紧。 -/
structure Chart {F : Fibred k} {U S : Test k} (a : Fam F U) (b : Fam F S) where
  V : Test k
  t : V ⟶ S
  r : V ⟶ U
  smooth : Smooth t.left
  surj : Surjective t.left
  compare : Nonempty (pull t b ≅ pull r a)
  covers : ∀ (s : S.left) (u : U.left), Same b s a u →
    ∃ v : V.left, t.left v = s ∧ r.left v = u

/-- 有限型代数叠的图册数据。点空间赋予图册的商拓扑。 -/
structure Moduli (k : Type) [Field k] where
  F : Fibred k
  descent : F.IsStack ((B k).overGrothendieckTopology @Etale)
  groupoids : ∀ (S : Test k) (b c : Fam F S) (f : b ⟶ c), IsIso f
  X : Type
  topology : TopologicalSpace X
  pt : ∀ {S : Test k}, Fam F S → S.left → X
  eq_iff : ∀ {S T : Test k} (b : Fam F S) (s : S.left) (c : Fam F T) (t : T.left),
    pt b s = pt c t ↔ Same b s c t
  change : ∀ {S T : Test k} (f : T ⟶ S) (b : Fam F S) (c : Fam F T),
    Nonempty (c ≅ pull f b) → ∀ t : T.left, pt c t = pt b (f.left t)
  U : Test k
  ft : LocallyOfFiniteType U.hom
  qc : QuasiCompact U.hom
  a : Fam F U
  quotient : @Topology.IsQuotientMap U.left X _ topology (pt a)
  chart : ∀ {S : Test k} (b : Fam F S), Chart a b

instance (M : Moduli k) : TopologicalSpace M.X := M.topology

abbrev origin (k : Type) [Field k] : (base k).left := IsLocalRing.closedPoint k

/-- 整的有限型 k 概形上的族，带一个纤维为 P 的 k 点。
选取 generic 时要求几何泛纤维为 Q，另一种情形只要求 Q 纤维稠密。 -/
def Family (M : Moduli k) (P Q : Fam M.F (base k)) (generic : Bool) : Prop :=
  ∃ (S : Test k) (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom)
    (_ : AlgebraicGeometry.IsIntegral S.left) (b : Fam M.F S) (i : base k ⟶ S),
    Same b (i.left (origin k)) P (origin k) ∧
    (if generic then ∃ η : S.left, IsGenericPoint η Set.univ ∧ Same b η Q (origin k)
     else Dense {s : S.left | Same b s Q (origin k)})

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (M : Moduli k)
    (P Q : Fam M.F (base k)),
    let p := M.pt P (origin k)
    let q := M.pt Q (origin k)
    (p ∈ closure ({q} : Set M.X) ↔ Family M P Q (generic := false)) ∧
    (Family M P Q (generic := true) ↔ ∃ u v : M.U.left, M.pt M.a u = q ∧
      M.pt M.a v = p ∧ IsClosed ({v} : Set M.U.left) ∧ u ⤳ v) ∧
    (Family M P Q (generic := true) → p ∈ closure ({q} : Set M.X)) ∧
    ((∃ C : Chart M.a Q, QuasiCompact C.t.left) →
      (p ∈ closure ({q} : Set M.X) ↔ Family M P Q (generic := true))) ∧
    ((∃ C : Chart M.a P, QuasiCompact C.t.left) →
      Family M P Q (generic := true) → p ≠ q → q ∉ closure ({p} : Set M.X)) := by sorry

end
end OMA.S_mo_451775_c2
