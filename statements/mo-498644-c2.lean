-- corrects: mo-498644
import Mathlib

/-!
# 正特征下具有有限类群的正规 ℚ-阶乘射影簇能否有非整的 Cox 环？

原题 https://mathoverflow.net/questions/498644 。这里依标题取有限 Weil 除子类群，
不把「有限」解释成「有限生成」。底域无需代数闭。

使用射影簇的泛点坐标描述。删去恒为零的坐标后，泛点为 [x₀:⋯:xₙ]，
在射影空间中取其约化闭包。第 i 张标准仿射图的坐标环正是 k[xⱼ/xᵢ]，
要求其分式域为 F。反过来，任意整射影簇的射影嵌入都给出这样的数据。
正规性采用 Krull 整环刻画，即各图是其高度一离散赋值环之交，赋值具有有限特征。
参见 https://stacks.math.columbia.edu/tag/0AVB 中 M = R 的情形。
同一素除子在不同图上给出 F 中同一个局部环，故用子环本身作索引。
反过来，这些交环都是整闭的，因为赋值环整闭。
-/

namespace OMA.S_mo_498644_c2

noncomputable section

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}
  (x : Fin (n + 1) → Fˣ)

/-- 射影闭包的标准仿射坐标环。 -/
def chart (i : Fin (n + 1)) : Subalgebra k F :=
  Algebra.adjoin k (Set.range fun j => (x j : F) / (x i : F))

/-- 高度一素理想处的局部化，作为函数域的子环。 -/
def onChart (A R : Subring F) : Prop :=
  ∃ (p : Ideal A) (_hp : p.IsPrime), p.height = 1 ∧
    R = (LocalSubring.ofPrime A p).toSubring

def PrimeDiv :=
  {R : Subring F // ∃ i, onChart (chart k x i).toSubring R}

abbrev Weil := PrimeDiv k x →₀ ℤ

/-- 主除子映射把每个非零有理函数送到它在各素除子上的阶数组成的有限和。 -/
abbrev Principal := Additive Fˣ →+ Weil k x

variable (d : Principal k x)

/-- 交环条件和标准化的离散赋值。加法同态的各分量以对应局部环为非负部，
且取到 1，因而恰好是该环的标准化阶数。 -/
def normalModel : Prop :=
  (∀ i, IsFractionRing (chart k x i) F) ∧
  (∀ i, ∀ y : F, y ∈ chart k x i ↔
    ∀ R : Subring F, onChart (chart k x i).toSubring R → y ∈ R) ∧
  (∀ P : PrimeDiv k x, ∀ f : Additive Fˣ, 0 ≤ d f P ↔ (f.toMul : F) ∈ P.val) ∧
  (∀ P : PrimeDiv k x, ∃ f : Additive Fˣ, d f P = 1)

/-- 每个 Weil 除子的某个正倍数在每一点局部主。
局部环包含于 P 的赋值环，表示该点落在素除子 P 上。 -/
def qFactorial : Prop :=
  ∀ D : Weil k x, ∃ m : ℕ, 0 < m ∧
    ∀ (i : Fin (n + 1)) (p : Ideal (chart k x i).toSubring) (_hp : p.IsPrime),
      ∃ f : Additive Fˣ, ∀ P : PrimeDiv k x,
        (LocalSubring.ofPrime (chart k x i).toSubring p).toSubring ≤ P.val →
        (m • D) P = d f P

abbrev Cl := Weil k x ⧸ d.range

/-- H⁰(X, O(D)) 在函数域中的描述。 -/
def sectionOf (D : Weil k x) (y : F) : Prop :=
  y = 0 ∨ ∃ f : Additive Fˣ, (f.toMul : F) = y ∧ ∀ P, 0 ≤ d f P + D P

/-- 用各类的代表元和主除子上的特征 χ 写出 Cox 环的乘法。
χ(E) 的主除子是 E。把次数 a 和 b 的截面相乘后乘以 χ(Dₐ + Dᵦ - Dₐ₊ᵦ)，
就得到 Dₐ₊ᵦ 的截面。这是按主除子关系取商后每个类只留一个代表元的写法。
类群有限，故直和元素就是截面族。单位元在零次上为 1，非整等价于存在
两个非零截面族，其乘积的每个分量都为零。 -/
def nonIntegralCox [Fintype (Cl k x d)] : Prop :=
  ∃ (D : Cl k x d → Weil k x) (χ : d.range →+ Additive Fˣ)
      (δ : Cl k x d → Cl k x d → d.range),
    D 0 = 0 ∧ (∀ a, QuotientAddGroup.mk' d.range (D a) = a) ∧
    (∀ E, d (χ E) = E.val) ∧
    (∀ a b, (δ a b).val = D a + D b - D (a + b)) ∧
    ∃ u v : Cl k x d → F,
      (∀ a, sectionOf k x d (D a) (u a)) ∧ (∀ a, sectionOf k x d (D a) (v a)) ∧
      u ≠ 0 ∧ v ≠ 0 ∧
      ∀ c, (∑ a, u a * v (c - a) * ((χ (δ a (c - a))).toMul : F)) = 0

end

theorem main :
    ∃ (k : Type) (_k : Field k) (p : ℕ) (_p : Fact p.Prime) (_char : CharP k p)
      (F : Type) (_F : Field F) (_alg : Algebra k F) (n : ℕ) (x : Fin (n + 1) → Fˣ)
      (d : Principal k x), normalModel k x d ∧ qFactorial k x d ∧
        ∃ _fin : Fintype (Cl k x d), nonIntegralCox k x d := by sorry

end OMA.S_mo_498644_c2
