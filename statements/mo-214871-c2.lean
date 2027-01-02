-- corrects: mo-214871
import Mathlib

/-!
# 正负封闭区域的体积、极值构造和覆盖
原题 https://mathoverflow.net/questions/214871

取闭单位球，II 型的候选点在单位球内量化。保留原题两个双向条件。
一维单位球本身是正测度的 I 型区域。维数至少二时，I 型零测，但可以有非孤立点。
所有 II 型区域都紧、关于原点对称、星形，并包含半径 √(m² - 1) 的闭球。

II 型的答案用有限几何构造的极限表示。取任意越来越细的有限网，
枚举网点子集，检验中心离边界的余量和每对中心的正负距离，
按等半径闭球并的体积选出最优者，再加入原点。任意收敛子列的极限都是极值区域。
第 k 步的体积至少为最大体积的 (1 - 4 rₖ)ⁿ 倍，其上确界给出精确答案。
覆盖按集合不相交、所占体积至少为 p% 理解。
-/

namespace OMA.S_mo_214871_c2

open Set Metric MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def B (n : ℕ) : Set (E n) := closedBall 0 1

def TypeI {n : ℕ} (S : Set (E n)) : Prop :=
  S ⊆ B n ∧ ∀ x, x ∈ S ↔ ∀ y ∈ S, x + y ∈ S ∨ x - y ∈ S

def Fits {n : ℕ} (m : ℝ) (x y : E n) : Prop :=
  ‖x + y‖ ≤ m ∨ ‖x - y‖ ≤ m

def TypeII {n : ℕ} (m : ℝ) (R : Set (E n)) : Prop :=
  R ⊆ B n ∧ ∀ x ∈ B n, x ∈ R ↔ ∀ y ∈ R, Fits m x y

noncomputable def radius (k : ℕ) : ℝ := ((k : ℝ) + 5)⁻¹

def Net {n : ℕ} (k : ℕ) (N : Finset (E n)) : Prop :=
  ↑N ⊆ B n ∧ ∀ x ∈ B n, ∃ y ∈ N, dist x y ≤ radius k

def Balls {n : ℕ} (k : ℕ) (C : Finset (E n)) : Set (E n) :=
  ⋃ x ∈ C, closedBall x (radius k)

def Allowed {n : ℕ} (m : ℝ) (k : ℕ) (N C : Finset (E n)) : Prop :=
  C ⊆ N ∧ (∀ x ∈ C, ‖x‖ ≤ 1 - radius k) ∧
    ∀ x ∈ C, ∀ y ∈ C, Fits (m - 2 * radius k) x y

def Best {n : ℕ} (m : ℝ) (k : ℕ) (N : Finset (E n)) (P : Compacts (E n)) : Prop :=
  ∃ C, Allowed m k N C ∧ (P : Set (E n)) = insert 0 (Balls k C) ∧
    ∀ D, Allowed m k N D → volume (Balls k D) ≤ volume (Balls k C)

def Covers {n : ℕ} (m p : ℝ) (q : ℕ) : Prop :=
  ∃ F : Fin q → Set (E n), (∀ i, TypeII m (F i)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    ENNReal.ofReal (p / 100) * volume (B n) ≤ volume (⋃ i, F i)

theorem main :
    (TypeI (B 1) ∧ 0 < volume (B 1)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ S : Set (E n), TypeI S → volume S = 0) ∧
      ∃ S : Set (E n), TypeI S ∧ 0 ∈ S ∧ 0 ∈ closure (S \ {0})) ∧
    ∀ (n : ℕ) (m : ℝ), 1 ≤ m → m ≤ Real.sqrt 2 →
      (∀ R : Set (E n), TypeII m R → IsCompact R ∧
        closedBall 0 (Real.sqrt (m^2 - 1)) ⊆ R ∧
        ∀ x ∈ R, ∀ a : ℝ, |a| ≤ 1 → a • x ∈ R) ∧
      (∀ k, ∃ N : Finset (E n), Net k N) ∧
      ∀ N : ℕ → Finset (E n), (∀ k, Net k (N k)) →
        (∃ P : ℕ → Compacts (E n), ∀ k, Best m k (N k) (P k)) ∧
        ∀ P : ℕ → Compacts (E n), (∀ k, Best m k (N k) (P k)) →
          (∃ (φ : ℕ → ℕ) (L : Compacts (E n)), StrictMono φ ∧
            Tendsto (P ∘ φ) atTop (𝓝 L)) ∧
          ∀ (φ : ℕ → ℕ) (L : Compacts (E n)), StrictMono φ →
            Tendsto (P ∘ φ) atTop (𝓝 L) →
            TypeII m (L : Set (E n)) ∧
            (∀ R : Set (E n), TypeII m R → volume R ≤ volume (L : Set (E n))) ∧
            (∀ k, ENNReal.ofReal ((1 - 4 * radius k) ^ n) * volume (L : Set (E n)) ≤
              volume (P k : Set (E n))) ∧
            volume (L : Set (E n)) = (⨆ k, volume (P k : Set (E n))) ∧
            ∀ p : ℝ, 0 ≤ p → p ≤ 100 → ∀ q : ℕ, Covers (n := n) m p q ↔
              (q = 0 ∧ p = 0) ∨ (q = 1 ∧
                ENNReal.ofReal (p / 100) * volume (B n) ≤ ⨆ k, volume (P k : Set (E n))) := by sorry

end OMA.S_mo_214871_c2
