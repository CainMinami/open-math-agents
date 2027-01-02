-- corrects: mo-109820
import Mathlib

/-!
# Freiman s-态射的范畴与泛环境群

原问 https://mathoverflow.net/questions/109820 （2012 年）还要求给出早期出处和工作概述。
交换群情形已有明确先例。T. Tao 与 V. Vu 在 *Additive Combinatorics*（Cambridge
University Press, 2006）§5.3, p. 220, Definition 5.21 之后、Remark 5.22 之前明确指出，
以加法集为对象、固定阶 k ≥ 1 的 Freiman 同态为箭头可得范畴。Remark 5.22 用元组的
和相等来定义内在关系。§5.5, Definition 5.37 和 Theorem 5.39 介绍了 Konyagin 与 Lev
对 k ≥ 2 的泛环境群构造，将自由交换群按等和关系取商，使每个 Freiman 映射唯一延拓。

在乘法情形，E. Breuillard、B. Green 与 T. Tao 的 *The structure of approximate groups*
（2011 年预印本 https://arxiv.org/pdf/1110.5008v1 第 3 页，Definition 1.1 之后）
将 Freiman 同态与乘法集范畴的箭头联系起来。他们考虑局部群中的有限非空集，
该处未逐阶给出原帖的符号条件。
后来的 S. A. Blanco 与 E. Haghverdi, *A categorical approach to additive combinatorics*
（2025 年，https://arxiv.org/abs/2501.02097v2 ，Proposition 4.18）将交换群情形的延拓表述为伴随。

这里用乘法记号写早期的交换群定义。先证明它恰好给出原问范畴在交换群子集之间的
全部箭头，因而特别涵盖书中的有限非空加法集。再把泛环境群伴随推广至原问的任意群、
任意子集和所有 s（含零），并证明交换化恢复书中的泛性质。文献年代及出处由上述引文
说明，任意群的推广不归于早期作者。原帖等式右边的 y₁ 按其结论和元组记号读作 yᵢ。
-/

namespace OMA.S_mo_109820_c2

open CategoryTheory

/-- 允许空集和无限集，环境群无需交换。 -/
structure Fr (s : ℕ) where
  ambient : GrpCat.{0}
  points : Set ambient

/-- 按下标顺序相乘，两边使用同一组符号，true 表示正指数。 -/
def word {s : ℕ} {G : Type} [Group G] (ε : Fin s → Bool) (x : Fin s → G) : G :=
  (List.ofFn fun i => if ε i then x i else (x i)⁻¹).prod

def Preserves {s : ℕ} (A : Fr s) {H : Type} [Group H] (f : A.points → H) : Prop :=
  ∀ (ε : Fin s → Bool) (x y : Fin s → A.points),
    word ε (fun i => (x i).val) = word ε (fun i => (y i).val) →
    word ε (f ∘ x) = word ε (f ∘ y)

instance frCategory (s : ℕ) : Category.{0} (Fr s) where
  Hom A B := {f : A.points → B.points // Preserves A (fun a => (f a).val)}
  id _ := ⟨id, fun _ _ _ h => h⟩
  comp f g := ⟨g.val ∘ f.val, fun ε x y h =>
    g.property ε (f.val ∘ x) (f.val ∘ y) (f.property ε x y h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- 将群视为自身的全子集，群同态作用于各点。 -/
def whole (s : ℕ) : GrpCat.{0} ⥤ Fr s where
  obj G := ⟨G, Set.univ⟩
  map {G H} f := ⟨fun x => ⟨f.hom x.val, Set.mem_univ _⟩, by
    intro ε x y h
    simpa only [word, map_list_prod, List.map_ofFn, Function.comp_def, apply_ite f.hom,
      map_inv] using congrArg f.hom h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 从伴随的单位读取生成元。 -/
def generator {s : ℕ} {U : Fr s ⥤ GrpCat.{0}} (adj : U ⊣ whole s)
    (A : Fr s) (x : A.points) : U.obj A :=
  ((adj.unit.app A).val x).val

/-- 要求生成元逐点嵌入、生成全群，且恰好保留原有的带符号关系。 -/
def Realizes {s : ℕ} (A : Fr s) {H : Type} [Group H] (j : A.points → H) : Prop :=
  Function.Injective j ∧ Subgroup.closure (Set.range j) = ⊤ ∧
    ∀ (ε : Fin s → Bool) (x y : Fin s → A.points),
      word ε (j ∘ x) = word ε (j ∘ y) ↔
      word ε (fun i => (x i).val) = word ε (fun i => (y i).val)

def commObject (s : ℕ) (G : CommGrpCat.{0}) (X : Set G) : Fr s :=
  ⟨GrpCat.of G, X⟩

/-- Tao–Vu 的等和条件，以交换群的乘法记号书写。 -/
def TaoVu (s : ℕ) {G H : Type} [CommGroup G] [CommGroup H] (X : Set G) (f : X → H) : Prop :=
  ∀ x y : Fin s → X, (∏ i, (x i).val) = (∏ i, (y i).val) →
    (∏ i, f (x i)) = (∏ i, f (y i))

/-- 早期范畴的箭头刻画、一般群情形的伴随，以及交换化后的唯一延拓。 -/
theorem main : ∀ s : ℕ,
    (∀ (G H : CommGrpCat.{0}) (X : Set G) (f : X → H),
      Preserves (commObject s G X) f ↔ TaoVu s X f) ∧
    ∃ (U : Fr s ⥤ GrpCat.{0}) (adj : U ⊣ whole s),
      (∀ A : Fr s, Realizes A (generator adj A)) ∧
      (∀ (G : CommGrpCat.{0}) (X : Set G),
        let A := commObject s G X
        let j : X → Abelianization (U.obj A) := Abelianization.of ∘ generator adj A
        Realizes A j ∧
        ∀ (H : CommGrpCat.{0}) (f : X → H), TaoVu s X f ↔
          ∃! φ : Abelianization (U.obj A) →* H, ∀ x, φ (j x) = f x) := by sorry

end OMA.S_mo_109820_c2
