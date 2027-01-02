-- corrects: mo-105910
import Mathlib

/-!
Duc Trung, https://mathoverflow.net/questions/105910 (CC BY-SA 3.0).

给定非共线模板的三个顶点（只用它们确定的边长约束）及每条无限直线
上的两个不同点。每条线分给一个顶点，三组均非空。目标是欧氏距离之和。
用正交投影去掉平行于直线的分量，故每项是到整条直线的距离。

采用精确实数运算和比较。在网格上枚举平移和两个反射法向量。
每组指定一条不同的代表线，其余线分配给最近的顶点，枚举所有代表线三元组。
只计算一次最小分数，返回达到该分数的所有索引。零法向量表示恒等变换。每个候选都精确保持边长。
分母 k 的枚举至多有 (2k+1)^9 * n^3 个候选。定理同时给出全局最优解
的存在性和有限搜索的加性误差证书。给定正容差 ε，目标值误差取 k > errorCoeff / ε 即可控制。
此外，随着 k 增大，每个返回位姿都趋近同一分组下的全局最优位姿集合。
位姿距离取三个对应顶点空间距离的最大值，允许最优解不唯一。
-/

namespace OMA.S_mo_105910_c2

noncomputable section
open scoped RealInnerProductSpace
open Submodule

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Pose := Fin 3 → V
abbrev Labels (n : ℕ) := Fin n → Fin 3

def Rigid (m p : Pose) : Prop :=
  ∀ j l, ‖p j - p l‖ = ‖m j - m l‖

def normalPart (v : V) := (ℝ ∙ v)ᗮ.starProjection

variable {n : ℕ}

def cost (a b : Fin n → V) (p : Pose) (g : Labels n) : ℝ :=
  ∑ i, ‖normalPart (b i - a i) (p (g i) - a i)‖

def size (m : Pose) : ℝ := ∑ j, ‖m j - m 0‖

def initialBound (m : Pose) (a : Fin n → V) : ℝ :=
  ∑ i, (size m + ‖a i‖)

def limitB (m : Pose) (a : Fin n → V) : ℝ :=
  1 + initialBound m a + size m + ∑ i, ‖a i‖

/-- 以第 r 条线为参考。平行方向的分母为零时，该项按零计算。 -/
def radius (m : Pose) (a b : Fin n → V) (r : Fin n) : ℝ :=
  limitB m a + ∑ i, (2 * limitB m a / ‖normalPart (b i - a i) (b r - a r)‖) * ‖b r - a r‖

def errorCoeff (m : Pose) (a b : Fin n → V) (r : Fin n) : ℝ :=
  n * (3 * radius m a b r + 48 * size m)

abbrev Grid (k : ℕ) := Fin 3 → Fin (2 * k + 1)

def node {k : ℕ} (u : Grid k) : V :=
  WithLp.toLp 2 (fun i => (((u i).val : ℝ) - k) / k)

def mirror (u : V) := (ℝ ∙ u)ᗮ.reflection

abbrev Index (n k : ℕ) := (Grid k × Grid k × Grid k) × (Fin 3 → Fin n)

def place {k : ℕ} (m : Pose) (R : ℝ) (s : Index n k) : Pose :=
  fun j => R • node s.1.1 +
    mirror (node s.1.2.2) (mirror (node s.1.2.1) (m j - m 0))

def nearest (d : Fin 3 → ℝ) : Fin 3 :=
  if d 0 ≤ d 1 then (if d 0 ≤ d 2 then 0 else 2) else (if d 1 ≤ d 2 then 1 else 2)

def assign (a b : Fin n → V) (p : Pose) (w : Fin 3 → Fin n) : Labels n :=
  fun i => if i = w 0 then 0 else if i = w 1 then 1 else if i = w 2 then 2 else
    nearest (fun j => ‖normalPart (b i - a i) (p j - a i)‖)

def candidates (n k : ℕ) : Finset (Index n k) :=
  Finset.univ.filter (fun s => ∀ j l, s.2 j = s.2 l → j = l)

def score {k : ℕ} (m : Pose) (a b : Fin n → V) (r : Fin n) (s : Index n k) : ℝ :=
  let p := place m (radius m a b r) s
  cost a b p (assign a b p s.2)

def search (m : Pose) (a b : Fin n → V) (r : Fin n) (k : ℕ) : Finset (Index n k) :=
  let pool := candidates n k
  let best := pool.inf (fun t => (score m a b r t : WithTop ℝ))
  pool.filter fun s => (score m a b r s : WithTop ℝ) ≤ best

theorem main : ∀ {n : ℕ} (_ : 200 < n) (m : Pose) (a b : Fin n → V) (r : Fin n),
    AffineIndependent ℝ m → (∀ i, a i ≠ b i) →
    ∃ (p : Pose) (g : Labels n), Rigid m p ∧ Function.Surjective g ∧
      (∀ q h, Rigid m q → Function.Surjective h → cost a b p g ≤ cost a b q h) ∧
      (∀ k : ℕ, 0 < k → (search m a b r k).Nonempty ∧
        ∀ s ∈ search m a b r k,
          let q := place m (radius m a b r) s
          let h := assign a b q s.2
          Rigid m q ∧ Function.Surjective h ∧
          cost a b q h ≤ cost a b p g + errorCoeff m a b r / k) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ s ∈ search m a b r k,
        let q := place m (radius m a b r) s
        let h := assign a b q s.2
        ∃ z, Rigid m z ∧ cost a b z h = cost a b p g ∧ dist q z < ε := by
  sorry

end
end OMA.S_mo_105910_c2
