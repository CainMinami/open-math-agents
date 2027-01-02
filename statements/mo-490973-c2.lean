-- corrects: mo-490973
import Mathlib

/-!
MathOverflow 490973 的否定答案。取笛卡尔对称幺半 ∞-范畴 τ≤1 Spaces。
对象用小群胚表示，映射空间用函子群胚表示，包括所有自然同构。
这里张量就是乘积，故原帖的附加条件 (*) 也成立。

采用群胚化计算余极限。将小图表看作其分类的左纤维化，总空间记为 X。
到常值 T 的锥构成从 X 到 T 的映射群胚，因为 T 中每条边都可逆。
用单纯集表示 X 时，该群胚就是 Fun(ho X, T)，其中 ho 是 nerve 的左伴随。
因此对所有 X 验证以下泛性质也覆盖所有小图表。逐点乘 K 对应于
总空间乘 nerve K，ho 保持乘积且 ho(nerve K) ≅ K。

对于离散空间组成的单纯图表，其几何实现由该单纯集本身表示，再取
1-截断。下面将这一计算用于真正的双边 bar，保留边及其三角形关系。
-/

namespace OMA.S_mo_490973_c2

open CategoryTheory SSet Simplicial

/-- 群胚化的泛性质，要求整个映射群胚等价。 -/
def Realizes {D L : Type} [SmallCategory D] [Groupoid.{0} L] (q : D ⥤ L) : Prop :=
  ∀ (T : Type) [Groupoid.{0} T], ((Functor.whiskeringLeft D L T).obj q).IsEquivalence

/-- 所有小总空间的群胚化存在，且分别与两侧的笛卡尔张量相容。 -/
def ColimitsAndTensor : Prop :=
  ∀ X : SSet.{0}, ∃ (L : Grpd.{0,0}) (q : hoFunctor.obj X ⥤ L),
    Realizes q ∧ ∀ K : Grpd.{0,0},
      Realizes (q.prod (𝟭 K)) ∧ Realizes ((𝟭 K).prod q)

/-- ∞-范畴的 epi 判据。对任意 T，预合成在映射空间上是单态射，
即在映射群胚上全忠实。这等价于沿自身作同伦推出后折叠映射为等价。 -/
def InfinityEpi {B L : Type} [Groupoid.{0} B] [Groupoid.{0} L] (p : B ⥤ L) : Prop :=
  ∀ (T : Type) [Groupoid.{0} T],
    ((Functor.whiskeringLeft B L T).obj p).Full ∧ ((Functor.whiskeringLeft B L T).obj p).Faithful

/-- N × M，保留代数参数以指定 bar 的边。 -/
structure Vertex (A N M : Type) where
  n : N
  m : M

section
variable (A N M : Type) [CommMonoid A] [MulAction A N] [MulAction A M]

/-- 交换性使 N 上的左作用也可写成右作用 n · a = a • n。
标号 a 的边从 (n, a • m) 指向 (a • n, m)。 -/
instance barCategory : SmallCategory (Vertex A N M) where
  Hom x y := {a : A // a • x.n = y.n ∧ a • y.m = x.m}
  id x := ⟨1, one_smul A x.n, one_smul A x.m⟩
  comp f g := ⟨g.val * f.val, by
    rw [mul_smul, f.property.1, g.property.1], by
    rw [mul_comm, mul_smul, g.property.2, f.property.2]⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

/-- 双边 bar 的 nerve 模型。长度 i 的链由起点的 n、依次的 i 个标号
和终点的 m 唯一指定，故第 i 层是 N × A^i × M。首尾两个面由模作用给出，
内部面将相邻标号相乘，退化插入单位元。 -/
def bar : SSet.{0} := nerve (Vertex A N M)

end

/-- 从离散的第零层到实现的典范映射。 -/
def degreeZero (X : SSet.{0}) {L : Type} [Groupoid.{0} L] (q : hoFunctor.obj X ⥤ L) :
    Discrete (X _⦋0⦌) ⥤ L :=
  Discrete.functor (fun x => q.obj ((hoFunctor.obj.equiv X).symm x))

/-- 在上述满足余极限条件的 ∞-范畴中，存在交换代数及左右模，
其相对张量积的第零层映射不是 epi。 -/
theorem main : ColimitsAndTensor ∧
    ∃ (A : Type) (_ : CommMonoid A) (N M : Type) (_ : MulAction A N) (_ : MulAction A M)
      (L : Grpd.{0,0}) (q : hoFunctor.obj (bar A N M) ⥤ L),
      Realizes q ∧ ¬ InfinityEpi (degreeZero (bar A N M) q) := by
  sorry

end OMA.S_mo_490973_c2
