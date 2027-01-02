-- corrects: mo-368270
import Mathlib

/-!
MathOverflow 368270, https://mathoverflow.net/questions/368270
原帖征求距离概念及文献。这里给出一种数学答案。固定预算，比较各价格下
扣除资源费用后的最大盒约束收益。等价的收益曲线可能来自不同的列分解，
故使用伪距离。T 取足以覆盖两组总收益除以预算的任意上界。
原问题存在消耗资源的部分使用列时，该列在两个方向的余量控制价格敏感性。
-/
namespace OMA.S_mo_368270_c2

structure LP (ι : Type) where
  a : ι → ℝ
  c : ι → ℝ
  ha : ∀ i, 0 ≤ a i
  hc : ∀ i, 0 ≤ c i

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def extend (P : LP ι) (E : LP κ) : LP (ι ⊕ κ) where
  a := Sum.elim P.a E.a
  c := Sum.elim P.c E.c
  ha := by rintro (i | j); exact P.ha i; exact E.ha j
  hc := by rintro (i | j); exact P.hc i; exact E.hc j

def feasible (P : LP ι) (B : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, P.a i * x i) ≤ B

def profit (P : LP ι) (x : ι → ℝ) := ∑ i, P.c i * x i

def dualFeasible (P : LP ι) (t : ℝ) (α : ι → ℝ) : Prop :=
  0 ≤ t ∧ ∀ i, 0 ≤ α i ∧ P.c i ≤ P.a i * t + α i

/-- 原始和对偶可行且目标值相同，给出两边最优性的证书。 -/
def optimal (P : LP ι) (B : ℝ) (x : ι → ℝ) (t : ℝ) : Prop :=
  feasible P B x ∧ ∃ α, dualFeasible P t α ∧ profit P x = B * t + ∑ i, α i

def curve (P : LP ι) (t : ℝ) := ∑ i, max (P.c i - P.a i * t) 0

noncomputable def gap (T : ℝ) (P : LP ι) (Q : LP κ) :=
  ⨆ t : Set.Icc (0 : ℝ) T, |curve P t - curve Q t|

def noise (T : ℝ) (P Q : LP ι) (E : LP κ) :=
  (∑ i, (|P.c i - Q.c i| + T * |P.a i - Q.a i|)) + ∑ j, E.c j

theorem main : ∀ (ι κ ν : Type) [Fintype ι] [Fintype κ] [Fintype ν]
    (P : LP ι) (Q : LP κ) (R : LP ν) (T : ℝ), 0 ≤ T →
    gap T P P = 0 ∧ 0 ≤ gap T P Q ∧ gap T P Q = gap T Q P ∧
    gap T P R ≤ gap T P Q + gap T Q R ∧
    (∀ P' : LP ι, gap T P (extend P' R) ≤ noise T P P' R) ∧
    (∀ (B : ℝ), 0 < B → (∑ i, P.c i) ≤ B * T → (∑ j, Q.c j) ≤ B * T →
      ∀ (x : ι → ℝ) (y : κ → ℝ) (s t : ℝ), optimal P B x s → optimal Q B y t →
      (∀ z, feasible P B z → profit P z ≤ profit P x) ∧
      (∀ i, P.a i * min (x i) (1 - x i) * |t - s| ≤ 2 * gap T P Q) ∧
      (∀ i, 0 < P.a i → 0 < x i → x i < 1 →
        |t - s| ≤ 2 * gap T P Q / (P.a i * min (x i) (1 - x i)))) := by sorry

end OMA.S_mo_368270_c2
