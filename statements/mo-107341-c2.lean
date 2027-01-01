-- corrects: mo-107341
import Mathlib

/-!
MathOverflow 107341, Minimum weight bipartite graph clique covering.
https://mathoverflow.net/questions/107341

邻接表 G 的每行给出该左顶点的全部邻点。允许一侧为空以覆盖孤立点。
a 是每个双团的固定开销，取零即原始目标。近似比针对非负费用。

复杂性部分给出从经典 NP 完全问题 Exact Cover by 3-Sets (Garey–Johnson,
SP2) 的显式多项式归约。输入是 n 个互异三元组在 3k 个元素上的关联矩阵。
输出仅在该矩阵上增添一行全 1，费用和阈值是尺寸与固定开销的多项式。
以一元编码写出所有数值后，输出的比特串是长度为多项式的固定表头拼接输入矩阵。
对每个固定自然数 a 都成立，包括零。这里形式化的是归约本身。

近似算法按相同邻域合并星，在两侧中选不同邻域较少的一侧。
只需转置、比较和筛选邻接表。给出整体近似比与按顶点度数逐项计费的上界。
当顶点免费且每个双团收费 1 时，目标就是双团数。另以有限搜索返回所有最优解。
-/
namespace OMA.S_mo_107341_c2

open Finset

abbrev Biclique (L R : Type) := Finset L × Finset R

variable {L R : Type}

def Covers (G : L → Finset R) (F : Finset (Biclique L R)) : Prop :=
  (∀ i, ∃ B ∈ F, i ∈ B.1) ∧
  (∀ j, ∃ B ∈ F, j ∈ B.2) ∧
  (∀ i, ∀ j ∈ G i, ∃ B ∈ F, i ∈ B.1 ∧ j ∈ B.2) ∧
  (∀ B ∈ F, ∀ i ∈ B.1, B.2 ⊆ G i)

def charge {W : Type} [AddCommMonoid W] (a : W) (l : L → W) (r : R → W)
    (B : Biclique L R) : W :=
  a + (∑ i ∈ B.1, l i) + ∑ j ∈ B.2, r j

def weight {W : Type} [AddCommMonoid W] (a : W) (l : L → W) (r : R → W)
    (F : Finset (Biclique L R)) : W :=
  ∑ B ∈ F, charge a l r B

/-! X3C 采用 k 个三元组覆盖全部 3k 个元素的等价表述。 -/
abbrev Matrix3 (n k : ℕ) := Fin n → Finset (Fin (3 * k))

def X3C {n k : ℕ} (A : Matrix3 n k) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ j, ∃ i ∈ S, j ∈ A i

def augmented {n k : ℕ} (A : Matrix3 n k) : Option (Fin n) → Finset (Fin (3 * k))
  | none => univ
  | some i => A i

def heavy (n k a : ℕ) := n * (a + 3 * (k + 1)) + k + 1

def rowCost (n k a : ℕ) : Option (Fin n) → ℕ
  | none => 1
  | some _ => heavy n k a

def budget (n k a : ℕ) := n * (a + heavy n k a + 3 * (k + 1)) + k

/-! 数值编码为连续的 1 后接一个 0。矩阵按行展开，公共顶点排在第一行。 -/
def unaryBits (x : ℕ) := List.replicate x true ++ [false]

def rowBits {m : ℕ} (s : Finset (Fin m)) := List.ofFn fun j => decide (j ∈ s)

def matrixBits {n m : ℕ} (G : Fin n → Finset (Fin m)) :=
  (List.ofFn fun i => rowBits (G i)).flatten

def decisionBits {n m : ℕ} (G : Option (Fin n) → Finset (Fin m)) (a b : ℕ)
    (l : Option (Fin n) → ℕ) (r : Fin m → ℕ) :=
  unaryBits (n + 1) ++ unaryBits m ++ unaryBits a ++ unaryBits b ++
  unaryBits (l none) ++ (List.ofFn fun i => unaryBits (l (some i))).flatten ++
  (List.ofFn fun j => unaryBits (r j)).flatten ++ rowBits (G none) ++
  matrixBits (fun i => G (some i))

def fixedBits (n k a : ℕ) :=
  unaryBits (n + 1) ++ unaryBits (3 * k) ++ unaryBits a ++ unaryBits (budget n k a) ++
  unaryBits 1 ++ (List.replicate n (unaryBits (heavy n k a))).flatten ++
  (List.replicate (3 * k) (unaryBits (k + 1))).flatten ++ List.replicate (3 * k) true

def X3CReduction : Prop :=
  ∀ n k a : ℕ, 0 < k →
    budget n k a + 1 = (n + 1) * (n * (a + 3 * (k + 1)) + k + 1) ∧
    (fixedBits n k a).length =
      (n + 2) + (3 * k + 1) + (a + 1) + (budget n k a + 1) + 2 +
      n * (heavy n k a + 1) + 3 * k * (k + 2) + 3 * k ∧
    ∀ A : Matrix3 n k, Function.Injective A → (∀ i, (A i).card = 3) →
      decisionBits (augmented A) a (budget n k a) (rowCost n k a) (fun _ => k + 1) =
        fixedBits n k a ++ matrixBits A ∧
      (X3C A ↔ ∃ F, Covers (augmented A) F ∧
        weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a)

section Approximation
variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def transpose (G : L → Finset R) (j : R) : Finset L :=
  univ.filter fun i => j ∈ G i

def patterns (G : L → Finset R) : Finset (Finset R) := univ.image G

def grouped (G : L → Finset R) : Finset (Biclique L R) :=
  let blocks := (patterns G).image fun s => (univ.filter (fun i => G i = s), s)
  let isolated := univ.filter fun j => transpose G j = ∅
  (insert (∅, isolated) blocks).erase (∅, ∅)

def width (G : L → Finset R) : ℕ :=
  min (patterns G).card (patterns (transpose G)).card

def approx (G : L → Finset R) : Finset (Biclique L R) :=
  if (patterns G).card ≤ (patterns (transpose G)).card then grouped G
  else (grouped (transpose G)).image Prod.swap

def degreeBound (G : L → Finset R) (a : ℝ) (l : L → ℝ) (r : R → ℝ) : ℝ :=
  ((width G : ℝ) + 1) * a +
    (∑ i, (max 1 (G i).card : ℕ) * l i) +
    ∑ j, (max 1 (transpose G j).card : ℕ) * r j

def Guarantee (G : L → Finset R) : Prop :=
  Covers G (approx G) ∧
  (approx G).card ≤ width G + 1 ∧
  width G ≤ min (Fintype.card L) (Fintype.card R) ∧
  ∀ F, Covers G F →
    weight (1 : ℕ) (fun _ => 0) (fun _ => 0) F = F.card ∧
    width G ≤ 2 ^ F.card ∧
    ∀ (a : ℝ) (l : L → ℝ) (r : R → ℝ), 0 ≤ a → (∀ i, 0 ≤ l i) → (∀ j, 0 ≤ r j) →
      weight a l r (approx G) ≤ ((width G : ℝ) + 1) * weight a l r F ∧
      weight a l r (approx G) ≤ degreeBound G a l r

instance (G : L → Finset R) (F : Finset (Biclique L R)) : Decidable (Covers G F) := by
  unfold Covers
  infer_instance

def minimizers {W : Type} [AddCommMonoid W] [LinearOrder W] (G : L → Finset R)
    (a : W) (l : L → W) (r : R → W) : Finset (Finset (Biclique L R)) :=
  let pool := univ.filter (Covers G)
  pool.filter fun F => ∀ H ∈ pool, weight a l r F ≤ weight a l r H

end Approximation

theorem main :
    X3CReduction ∧
    ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (G : L → Finset R), Guarantee G ∧
      ∀ (W : Type) [AddCommMonoid W] [LinearOrder W] (a : W) (l : L → W) (r : R → W),
        (minimizers G a l r).Nonempty ∧
        ∀ F, F ∈ minimizers G a l r ↔
          Covers G F ∧ ∀ H, Covers G H → weight a l r F ≤ weight a l r H := by sorry

end OMA.S_mo_107341_c2
