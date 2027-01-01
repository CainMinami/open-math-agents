-- corrects: mo-499861
import Mathlib

/-!
MathOverflow 499861. 给每个匹配一种颜色，按顶点顺序定向。
从各色的带符号邻接表出发，每步让两个端点之一沿指定颜色走一步，
将两种选择的带符号计数相加。至多 n² 步所得的表确定具体子代数。
两个输入即使顶点数、颜色数不同，也可以用有限个表上的线性映射条件
判定抽象 Lie 代数是否同构。映射无须保持颜色或指定生成元。
-/

namespace OMA.S_mo_499861_c2

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable scoped instance matrixLie (n : ℕ) : LieRing (Mat n) :=
  LieRing.ofAssociativeRing

structure Family (n m : ℕ) where
  edges : Fin m → Finset (Fin n × Fin n)
  ordered : ∀ k, ∀ e ∈ edges k, e.1 < e.2
  matching : ∀ k, ∀ e ∈ edges k, ∀ f ∈ edges k, e ≠ f →
    Disjoint ({e.1, e.2} : Set (Fin n)) {f.1, f.2}
  separate : Pairwise fun k l => Disjoint (edges k) (edges l)

variable {n m p q : ℕ}

noncomputable def gen (F : Family n m) (k : Fin m) : Mat n :=
  ∑ e ∈ F.edges k, (Matrix.single e.1 e.2 1 - Matrix.single e.2 e.1 1)

noncomputable def alg (F : Family n m) : LieSubalgebra ℝ (Mat n) :=
  LieSubalgebra.lieSpan ℝ (Mat n) (Set.range (gen F))

noncomputable def step (F : Family n m) (k : Fin m) (A : Mat n) : Mat n :=
  Matrix.of fun i j => ∑ t, (gen F k i t * A t j + gen F k j t * A i t)

def tables (F : Family n m) : ℕ → Set (Mat n)
  | 0 => Set.range (gen F)
  | d + 1 => tables F d ∪ ⋃ k, step F k '' tables F d

def cols (F : Family n m) := tables F (n * n)

noncomputable def space (F : Family n m) := Submodule.span ℝ (cols F)

def compatible (F : Family n m) (G : Family p q) : Prop :=
  ∃ (u : Mat n →ₗ[ℝ] Mat p) (v : Mat p →ₗ[ℝ] Mat n),
    (∀ A ∈ cols F, u A ∈ space G ∧ v (u A) = A) ∧
    (∀ B ∈ cols G, v B ∈ space F ∧ u (v B) = B) ∧
    ∀ A ∈ cols F, ∀ B ∈ cols F, u (A * B - B * A) = u A * u B - u B * u A

theorem main : ∀ {n m : ℕ} (F : Family n m),
    alg F ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ ∧
    (cols F).Finite ∧ (alg F).toSubmodule = space F ∧
    ∀ {p q : ℕ} (G : Family p q),
      Nonempty (LieEquiv ℝ (alg F) (alg G)) ↔ compatible F G := by sorry

end OMA.S_mo_499861_c2
