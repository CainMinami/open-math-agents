-- corrects: mo-173259
import Mathlib

/-!
# 从两条双曲线上的取值恢复 Tutte 多项式
https://mathoverflow.net/questions/173259

原题未指定概率分布、次数界或采样集。第一问给出依赖这些输入的精确生成函数公式。
Ω 可以枚举带标号的平面图，也可以每个同构类只取一个代表，权重可以集中在
连通非树、二分图或最大度数至多三的图上。计算对任意有限简单图族成立。
D 是允许的指数对集合，例如总次数不超过 d 的三角形。S 可以包含任意额外代数点，
在 ℂ 中的等式等价于在相应数域中逐坐标比较。
基活动度定义参见 Bernardi、Kálmán、Postnikov 的 Tutte polynomials for polymatroids 第 2 节。

第二问给出一个图论充分条件及明确的有限采样方案。连通且边数等于顶点数的图
恰是单圈图。候选多项式只有非负整数和 D 的限制，不要求来自图。
-/

namespace OMA.S_mo_173259_c2

open Finset Filter
noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Domain := Finset (ℕ × ℕ)
abbrev Samples := Finset (ℂ × ℂ)
abbrev Table (D : Domain) := ↥D → ℕ

variable {n : ℕ}

open Classical in
/-- 图拟阵的基，即极大无环生成子图。 -/
def forests (G : Graph n) : Finset (Graph n) :=
  univ.filter fun T => Maximal (fun H : Graph n => H ≤ G ∧ H.IsAcyclic) T

open Classical in
def exchange (G T : Graph n) (e f : Sym2 (Fin n)) : Prop :=
  ∃ U ∈ forests G, U.edgeFinset = insert f (T.edgeFinset.erase e)

open Classical in
/-- 固定边全序。基内、基外的边分别在不能与更小的边交换时内活、外活。 -/
def activity (G T : Graph n) : ℕ × ℕ :=
  let ord := Fintype.equivFin (Sym2 (Fin n))
  let I := T.edgeFinset
  let E := G.edgeFinset \ I
  ((I.filter fun e => ¬ ∃ f ∈ E, ord f < ord e ∧ exchange G T e f).card,
   (E.filter fun f => ¬ ∃ e ∈ I, ord e < ord f ∧ exchange G T e f).card)

/-- 给定的次数范围容纳完整的 Tutte 多项式。 -/
def Covers (D : Domain) (G : Graph n) : Prop :=
  ∀ T ∈ forests G, activity G T ∈ D

/-- Tutte 多项式的标准基活动度展开，每个生成森林贡献一个单项式。 -/
def tutte (D : Domain) (G : Graph n) : Table D :=
  fun p => ((forests G).filter fun T => activity G T = p.val).card

variable {D : Domain}

def value {R : Type} [CommSemiring R] (c : Table D) (x y : R) : R :=
  ∑ p : ↥D, (c p : R) * x ^ p.val.1 * y ^ p.val.2

def dataAt (S : Samples) (c : Table D) : ↥S → ℂ :=
  fun z => value c z.val.1 z.val.2

/-- 从图直接得到的取值，与候选表的次数范围 D 无关。 -/
def tutteValue {R : Type} [CommSemiring R] (G : Graph n) (x y : R) : R :=
  ∑ T ∈ forests G, x ^ (activity G T).1 * y ^ (activity G T).2

def observations (S : Samples) (G : Graph n) : ↥S → ℂ :=
  fun z => tutteValue G z.val.1 z.val.2

def UniqueL (D : Domain) (S : Samples) (G : Graph n) : Prop :=
  ∃! c : Table D, dataAt S c = observations S G

/-- 每个因子对应一个未知系数，指数是该单项式对全部采样值的贡献向量。
相乘时向量相加，重数相乘。B 是每个系数的截断上界。 -/
def productSeries (D : Domain) (S : Samples) (B : ℕ) :
    AddMonoidAlgebra ℕ (↥S → ℂ) :=
  ∏ p : ↥D, ∑ k : Fin (B + 1), AddMonoidAlgebra.single
    (fun z : ↥S => (k.val : ℂ) * z.val.1 ^ p.val.1 * z.val.2 ^ p.val.2) 1

def sampleMultiplicity (D : Domain) (S : Samples) (B : ℕ) (G : Graph n) : ℕ :=
  (productSeries D S B).coeff (observations S G)

open Classical in
def probability {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (event : Ω → Prop) : ℝ :=
  ∑ a, if event a then w a else 0

/-- (2,2) 以及 (1+1/(b-1),b)、(b,1+1/(b-1)) 在 H₁ 上，最后一点在 H₂ 上。
先取 (2,2)，再取至少为 2 且大于其测量值的整数 b 即可。 -/
def probes (b : ℕ) : Samples :=
  {(2, 2), (1 + 1 / ((b : ℂ) - 1), (b : ℂ)),
   ((b : ℂ), 1 + 1 / ((b : ℂ) - 1)), ((b : ℂ), 1 + 2 / ((b : ℂ) - 1))}

open Classical in
theorem main :
    (∀ (n : ℕ) (Ω : Type) [Fintype Ω] (G : Ω → Graph n) (w : Ω → ℝ)
        (D : Domain) (S : Samples),
      (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 → (∀ a, Covers D (G a)) →
      (∀ᶠ B : ℕ in atTop,
        probability w (fun a => UniqueL D S (G a)) =
        probability w (fun a => sampleMultiplicity D S B (G a) = 1)) ∧
      (∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ((x : ℂ), (y : ℂ)) ∈ S →
        probability w (fun a => UniqueL D S (G a)) =
        probability w (fun a =>
          sampleMultiplicity D S ⌊tutteValue (G a) x y⌋₊ (G a) = 1))) ∧
    (∀ (n : ℕ) (G : Graph n) (D : Domain) (S : Samples) (b : ℕ),
      G.Connected → G.edgeFinset.card = n →
      (∀ i j : ℕ, i + j ≤ n → (i,j) ∈ D) →
      2 ≤ b → tutteValue G (2 : ℕ) 2 < b → probes b ⊆ S →
      Covers D G ∧ UniqueL D S G) := by sorry

end
end OMA.S_mo_173259_c2
