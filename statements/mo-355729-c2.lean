-- corrects: mo-355729
import Mathlib

/-!
# 乘积受约束的矩阵最小二乘问题

原题为 Yin Mingzhou 的 https://mathoverflow.net/questions/355729 （CC BY-SA 4.0）。

以部分乘积 A 为状态。从 A 到 B 的因子为 B A⁻¹，起点和终点都固定为 I。
各层在同一有限网格上做逆向动态规划，每个状态只存一条最优后缀和它的费用。
当 k ≥ 1 时，网格步长为 1/k，坐标范围为 [-k,k]，只保留可逆矩阵，并显式加入 I。
k = 0 时只有初始状态 I。
有限最小值允许任意打破平局。以精确实数运算计，work 统计所有层生成的
候选项数（每项计算一次单因子损失），不计制备网格或单次矩阵运算的位复杂度。
固定维数与分辨率时，该计数对因子数呈线性增长。网格大小随矩阵维数的平方
呈指数增长。误差常数依赖于输入。
-/

namespace OMA.S_mo_355729_c2

open Filter Topology
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Family (m n : ℕ) := Fin (m+1) → Mat n

variable {m n : ℕ}

def orderedProduct (Q : Family m n) : Mat n := (List.ofFn Q).reverse.prod

def feasible (Q : Family m n) : Prop :=
  orderedProduct Q = 1 ∧ ∀ i, IsUnit (Q i)

def stage (X Y Q : Mat n) : ℝ := ∑ i, ∑ j, ((Q * X - Y) i j)^2

def loss (X Y Q : Family m n) : ℝ := ∑ i, stage (X i) (Y i) (Q i)

abbrev Digit (k : ℕ) := ↥(Finset.Icc (-(k:ℤ)^2) ((k:ℤ)^2))

open Classical in
def grid (n k : ℕ) : Finset (Mat n) :=
  insert 1 ((Finset.univ.image (fun d : Fin n → Fin n → Digit k =>
    Matrix.of fun i j => ((d i j).val : ℝ) / k)).filter IsUnit)

structure Plan (m n : ℕ) where
  cost : ℝ
  path : Family m n

structure Table (m n k : ℕ) where
  rows : Multiset (Mat n × Plan m n)
  covers : ∀ A ∈ grid n k, ∃ p, (A,p) ∈ rows
  work : ℕ

variable {k : ℕ}

def pick (s : Multiset (Plan m n)) (h : s ≠ 0) : Plan m n :=
  (Multiset.exists_min_image Plan.cost h).choose

def tabulate (k w : ℕ) (f : Mat n → Multiset (Plan m n)) (h : ∀ A, f A ≠ 0) :
    Table m n k where
  rows := (grid n k).val.map fun A => (A, pick (f A) (h A))
  covers := by
    intro A hA
    exact ⟨_, Multiset.mem_map.mpr ⟨A, hA, rfl⟩⟩
  work := w + ∑ A ∈ grid n k, (f A).card

def extend (X Y A : Mat n) (r : Mat n × Plan m n) : Plan (m+1) n :=
  let Q := r.1 * A⁻¹
  ⟨stage X Y Q + r.2.cost, Fin.cons Q r.2.path⟩

def step (X Y : Mat n) (T : Table m n k) : Table (m+1) n k :=
  tabulate k T.work (fun A => T.rows.map (extend X Y A)) (by
    intro A
    obtain ⟨p, hp⟩ := T.covers 1 (by simp [grid])
    intro e
    have h : extend X Y A (1,p) ∈ T.rows.map (extend X Y A) :=
      Multiset.mem_map.mpr ⟨(1,p), hp, rfl⟩
    rw [e] at h
    simp at h)

def dp (k : ℕ) : {m : ℕ} → Family m n → Family m n → Table m n k
  | 0, X, Y => tabulate k 0 (fun A => {⟨stage (X 0) (Y 0) A⁻¹, fun _ => A⁻¹⟩})
      (by simp)
  | _+1, X, Y => step (X 0) (Y 0) (dp k (Fin.tail X) (Fin.tail Y))

def output (X Y : Family m n) (k : ℕ) : Plan m n :=
  ((dp k X Y).covers 1 (by simp [grid])).choose

theorem main :
    ∀ (m n : ℕ) (X Y : Family m n), (∀ i, IsUnit (X i)) → (∀ i, IsUnit (Y i)) →
    (∀ k : ℕ, (dp k X Y).work ≤ (m+1) * (1 + (2*k^2+1)^(n*n))^2 ∧
      feasible (output X Y k).path ∧
      (output X Y k).cost = loss X Y (output X Y k).path) ∧
    ∃ Z : Family m n, feasible Z ∧ (∀ Q, feasible Q → loss X Y Z ≤ loss X Y Q) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
        0 ≤ loss X Y (output X Y k).path - loss X Y Z ∧
        loss X Y (output X Y k).path - loss X Y Z ≤ C / k) ∧
      Tendsto (fun k => loss X Y (output X Y k).path) atTop (𝓝 (loss X Y Z)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => (output X Y (φ k)).path) atTop (𝓝 Z) := by sorry

end
end OMA.S_mo_355729_c2
