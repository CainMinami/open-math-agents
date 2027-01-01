-- corrects: mo-260191
import Mathlib

namespace OMA.S_mo_260191_c2

/-!
MathOverflow 260191 询问这一推广的文献出处和统计用途。
https://mathoverflow.net/questions/260191/a-generalization-of-pbibds

R. A. Bailey、P. J. Cameron、P. Dobcsányi、J. P. Morgan 和 L. H. Soicher
在《Designs on the Web》第 4.6、4.7 节讨论了方差与部分平衡。
https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/dotw.pdf

在二元、等重复、区组大小相同的不完全区组设计中，原帖的推广等价于文献中的
pairwise h-balance。下面还给出它在处理对比方差中的应用，并证明该推广严格扩大了设计的范围。

用 Setoid 表示有序点对的划分。商集的元素就是 m+1 个非空关系类，其中对角线为第零类。
这样无需指定类的编号，也不预设类数。
-/

abbrev PairPartition (v : ℕ) := Setoid (Fin v × Fin v)
abbrev Mat (v : ℕ) := Matrix (Fin v) (Fin v) ℝ
abbrev Blocks (v b : ℕ) := Fin b → Finset (Fin v)

variable {v b : ℕ}

def Regular (D : Blocks v b) (k r : ℕ) : Prop :=
  0 < k ∧ k < v ∧ 0 < r ∧ (∀ t, (D t).card = k) ∧
  ∀ x, (Finset.univ.filter fun t => x ∈ D t).card = r

def concurrence (D : Blocks v b) (x y : Fin v) : ℕ :=
  (Finset.univ.filter fun t => x ∈ D t ∧ y ∈ D t).card

def Homogeneous (S : PairPartition v) : Prop :=
  ∀ x y, S.r (x,x) (y,y)

def Stable (S : PairPartition v) : Prop :=
  (∀ p q, S.r p q → (p.1 = p.2 ↔ q.1 = q.2)) ∧
  (∀ p q, S.r p q → S.r p.swap q.swap)

/-- 用代表元 i 和 j 指定经过中间点的两步各自所属的关系类。 -/
noncomputable def intersectionNumber (S : PairPartition v) (i j p : Fin v × Fin v) : ℕ :=
  Nat.card { y : Fin v // S.r (p.1,y) i ∧ S.r (y,p.2) j }

def Scheme (S : PairPartition v) : Prop :=
  Homogeneous S ∧ Stable S ∧
  ∀ p q, S.r p q → ∀ i j, intersectionNumber S i j p = intersectionNumber S i j q

def SymmetricScheme (S : PairPartition v) : Prop := ∀ p, S.r p p.swap

/-- 各类内固定的共现次数就是 λ 参数，对角类取 λ₀ = r。 -/
def Fits (D : Blocks v b) (S : PairPartition v) : Prop :=
  ∀ p q, S.r p q → concurrence D p.1 p.2 = concurrence D q.1 q.2

def GeneralizedPBIBD (D : Blocks v b) (k r : ℕ) (S : PairPartition v) : Prop :=
  Regular D k r ∧ Scheme S ∧ Fits D S

def OnClasses (S : PairPartition v) (A : Mat v) : Prop :=
  ∀ p q, S.r p q → A p.1 p.2 = A q.1 q.2

/-- 各类示性矩阵的实线性张成空间恰由在每一类上取常值的矩阵组成。 -/
def Coherent (S : PairPartition v) : Prop :=
  Stable S ∧ ∀ A B : Mat v, OnClasses S A → OnClasses S B → OnClasses S (A * B)

def PairwiseHBalanced (D : Blocks v b) : Prop :=
  ∃ S : PairPartition v, Coherent S ∧ Fits D S ∧ Homogeneous S ∧
    ∀ T : PairPartition v, Coherent T → Fits D T → ∀ p q, T.r p q → S.r p q

/-- 信息矩阵 rI − Λ/k 加上到常向量空间的投影 J/v。 -/
noncomputable def adjusted (D : Blocks v b) (k r : ℕ) : Mat v :=
  Matrix.of fun x y => (if x = y then (r : ℝ) else 0) -
    (concurrence D x y : ℝ) / k + 1 / (v : ℝ)

/-- 当 G 是调整后矩阵的逆时，这是处理差 x − y 的方差因子。
常向量方向的投影在取差时抵消。 -/
def contrast (G : Mat v) : Mat v :=
  Matrix.of fun x y => G x x + G y y - G x y - G y x

/-- 证明与文献定义的等价性、连通设计的成对方差因子在类内恒定，
并给出不相容于任何对称关联方案的设计。 -/
theorem main :
    (∀ (v b k r : ℕ) (D : Blocks v b), Regular D k r →
      ((∃ S, GeneralizedPBIBD D k r S) ↔ PairwiseHBalanced D)) ∧
    (∀ (v b k r : ℕ) (D : Blocks v b) (S : PairPartition v),
      GeneralizedPBIBD D k r S → ∀ G : Mat v, adjusted D k r * G = 1 →
        OnClasses S G ∧ OnClasses S (contrast G)) ∧
    (∃ (v b k r : ℕ) (D : Blocks v b) (S : PairPartition v),
      2 < k ∧ 2 < r ∧ GeneralizedPBIBD D k r S ∧
      (∀ x y, 0 < concurrence D x y) ∧
      ¬ ∃ T : PairPartition v, GeneralizedPBIBD D k r T ∧ SymmetricScheme T) := by sorry

end OMA.S_mo_260191_c2
