-- corrects: mo-275369
import Mathlib

/-!
# 用非阿贝尔群张量积构造 Gassmann–Sunada 三元组
https://mathoverflow.net/questions/275369

对群 G 的两个正规子群 M、N，使用相互共轭作用下的 Brown–Loday 张量积。
从 [M,N] 中任意一个三元组出发，沿张量积的交换子映射 κ 取子群原像。
当两个因子都取为同一个完美群时，这直接适用于该群中的三元组。
张量积采用左共轭约定，参见 Brown、Johnson、Robertson 的
*Some Computations of Non-Abelian Tensor Products of Groups*，
https://groupoids.org.uk/pdffiles/non-abel-tensor.pdf 。

对任意输入群 U，取正则花环积 U ≀ C₂ 的非阿贝尔张量平方。
交换子落在基群中，取其单位元坐标得到从张量平方到 U 的满射 π。
交换两个坐标的翻转元与自身的张量是 π 的核中的非单位中心元。
当 U 有限时，新群仍然有限，且阶严格增大。

两种构造都保持子群的不共轭性。它们的“平凡性”有精确的含义，
即新陪集作用都由原作用沿满射拉回。κ 的核是中心子群，因此 κ
要么是同构，要么在两个作用中引入非平凡的公共核。π 总会引入
非平凡的公共核，故不满足 K. Thas 在 *Isospectral drums and simple groups*
第 4.1–4.2 节讨论的 FF 条件（https://arxiv.org/abs/1507.01968）。
这只判定上述构造的平凡性，不断言所有张量积构造都平凡。
-/

namespace OMA.S_mo_275369_c2

open scoped commutatorElement

/-- 逐个共轭类比较交集的基数，也适用于无限群。 -/
def Gassmann {U : Type} [Group U] (V W : Subgroup U) : Prop :=
  ∀ u : U, Nonempty ({v : V // IsConj (v : U) u} ≃ {w : W // IsConj (w : U) u})

def Conjugate {U : Type} [Group U] (V W : Subgroup U) : Prop :=
  ∃ u : U, ∀ x : U, x ∈ V ↔ u * x * u⁻¹ ∈ W

variable {G : Type} [Group G]

def act {H : Subgroup G} [h : H.Normal] (g : G) (x : H) : H :=
  ⟨g * x.val * g⁻¹, h.conj_mem _ x.property g⟩

/-- 左共轭约定下的 Brown–Loday 关系。 -/
def relations (M N : Subgroup G) [M.Normal] [N.Normal] : Set (FreeGroup (M × N)) :=
  {r | (∃ (x a : M) (y : N), r = FreeGroup.of (x * a, y) *
      (FreeGroup.of (act x.val a, act x.val y) * FreeGroup.of (x, y))⁻¹) ∨
    (∃ (x : M) (y b : N), r = FreeGroup.of (x, y * b) *
      (FreeGroup.of (x, y) * FreeGroup.of (act y.val x, act y.val b))⁻¹)}

abbrev Tensor (M N : Subgroup G) [M.Normal] [N.Normal] :=
  PresentedGroup (relations M N)

def tensor {M N : Subgroup G} [M.Normal] [N.Normal] (x : M) (y : N) : Tensor M N :=
  PresentedGroup.of (x, y)

/-- 陪集作用沿满射拉回，几乎共轭性得以保持，且拉回后的子群共轭当且仅当原子群共轭。 -/
def LiftsTriples {T U : Type} [Group T] [Group U] (π : T →* U) : Prop :=
  Function.Surjective π ∧
  (∀ H : Subgroup U, π.ker ≤ H.comap π ∧
    ∃ e : (T ⧸ H.comap π) ≃ (U ⧸ H), ∀ (t : T) q, e (t • q) = π t • e q) ∧
  ∀ V W : Subgroup U, Gassmann V W →
    Gassmann (V.comap π) (W.comap π) ∧
    (Conjugate (V.comap π) (W.comap π) ↔ Conjugate V W)

abbrev Wreath (U : Type) := U ≀ᵣ Multiplicative (ZMod 2)

abbrev Square (U : Type) [Group U] :=
  Tensor (⊤ : Subgroup (Wreath U)) (⊤ : Subgroup (Wreath U))

theorem main :
    (∀ (G : Type) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal],
      ∃ κ : Tensor M N →* ↥⁅M, N⁆,
        (∀ (x : M) (y : N), (κ (tensor x y)).val = ⁅x.val, y.val⁆) ∧
        κ.ker ≤ Subgroup.center (Tensor M N) ∧
        (Finite M → Finite N → Finite (Tensor M N)) ∧ LiftsTriples κ) ∧
    (∀ (U : Type) [Group U], ∃ π : Square U →* U,
      (∀ x y : (⊤ : Subgroup (Wreath U)), π (tensor x y) = ⁅x.val, y.val⁆.left 1) ∧
      (∃ t : Square U, t ≠ 1 ∧ t ∈ π.ker ∧ t ∈ Subgroup.center (Square U)) ∧
      (Finite U → Finite (Square U)) ∧ LiftsTriples π) := by sorry

end OMA.S_mo_275369_c2
