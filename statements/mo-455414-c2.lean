-- corrects: mo-455414
import Mathlib

/-!
MathOverflow 455414，Quotient of a F_n group which is F_n

给出高阶问题的一个充分条件。商映射有受控截面时，商群继承 F_n。
特别地，这适用于所有分裂扩张。

采用离散群 F_n 的 Vietoris–Rips 等价刻画，即粗 (n−1) 连通性。
参见 Pragmatic finiteness properties of locally compact groups
https://doi.org/10.1007/s00229-025-01642-x 。这里直接以该刻画为定义，
不另行形式化它与有限 n 骨架定义的等价性。
-/

namespace OMA.S_mo_455414_c2

/-- 有限尺度由允许的左差 x⁻¹y 组成。受控映射将每个有限尺度送入某个有限尺度。 -/
def Controlled {G H : Type} [Group G] [Group H] (f : G → H) : Prop :=
  ∀ A : Set G, A.Finite → ∃ B : Set H, B.Finite ∧
    ∀ x y : G, x⁻¹ * y ∈ A → (f x)⁻¹ * f y ∈ B

/-- 连续映射到尺度 A 的 Rips 复形，用有限个顶点和连续重心坐标表示。
球面和闭球紧致，像落在有限子复形中。用所有实值函数的加权和记录点，
使重复顶点的权重自动相加，且单点示性函数可以读出每个坐标。 -/
def RipsMap {G : Type} [Group G] (A : Set G) {X : Type} [TopologicalSpace X]
    (p : X → (G → ℝ) → ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → G) (w : Fin m → X → ℝ),
    (∀ i, Continuous (w i)) ∧
    (∀ i x, 0 ≤ w i x) ∧
    (∀ x, ∑ i, w i x = 1) ∧
    (∀ x i j, 0 < w i x → 0 < w j x → (v i)⁻¹ * v j ∈ A) ∧
    ∀ x φ, p x φ = ∑ i, w i x * φ (v i)

abbrev Sphere (k : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

abbrev Disk (k : ℕ) :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

def boundary {k : ℕ} (x : Sphere k) : Disk k :=
  ⟨x.val, Metric.sphere_subset_closedBall x.property⟩

/-- 在每个含单位元的有限尺度 A，存在统一的较大尺度 B，使所有维数
k < n 的球面映射都能延拓到闭球。k = 0 对应连通性。 -/
def TypeF (n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ A : Set G, A.Finite → 1 ∈ A →
    ∃ B : Set G, B.Finite ∧ A ⊆ B ∧
      ∀ k : ℕ, k < n → ∀ p : Sphere k → (G → ℝ) → ℝ, RipsMap A p →
        ∃ q : Disk k → (G → ℝ) → ℝ, RipsMap B q ∧ ∀ x, q (boundary x) = p x

/-- 高阶有限性对有受控截面的商群成立，特别是对分裂商群成立。 -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      TypeF n G →
      ((∀ s : (G ⧸ N) → G, Function.RightInverse s (QuotientGroup.mk' N) →
        Controlled s → TypeF n (G ⧸ N)) ∧
       (∀ s : (G ⧸ N) →* G, Function.RightInverse s (QuotientGroup.mk' N) →
        TypeF n (G ⧸ N))) := by
  sorry

end OMA.S_mo_455414_c2
