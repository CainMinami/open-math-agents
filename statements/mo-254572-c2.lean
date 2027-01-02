-- corrects: mo-254572
import Mathlib

/-!
多元 Hermite 插值的一个选点准则。固定查询预算 q+1，在紧凸区域 D 上，
从任意非空紧的互异节点配置族 A（如限制最小间距）中最小化一致误差上界。
只需各节点至 m 阶的导数数据，另给出 m+1 阶导数范数上界。
jet 是多元 Taylor 多项式。用距离平方的乘积构造多项式权重，再用有限
几何级数校正使权重之和恒为一。节点处与 jet 的差为 m+1 阶大 O，
即整个 m 阶 Taylor 展开相同。最优性针对所给上界及该插值公式。
原题 https://mathoverflow.net/questions/254572
-/
namespace OMA.S_mo_254572_c2
noncomputable section
open scoped Topology
variable {n q : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Nodes (n q : ℕ) := Fin (q+1) → Space n

def jet (m : ℕ) (f : Space n → ℝ) (a x : Space n) : ℝ :=
  ∑ k ∈ Finset.range (m+1), (k.factorial : ℝ)⁻¹ *
    iteratedFDeriv ℝ k f a (fun _ => x - a)

def basis (s : Nodes n q) (i : Fin (q+1)) (x : Space n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, ‖x - s j‖ ^ 2 / ‖s i - s j‖ ^ 2

def defect (m : ℕ) (s : Nodes n q) (x : Space n) : ℝ :=
  1 - ∑ i, basis s i x ^ (m+1)

def weight (m : ℕ) (s : Nodes n q) (i : Fin (q+1)) (x : Space n) : ℝ :=
  basis s i x ^ (m+1) * (∑ k ∈ Finset.range (m+1), defect m s x ^ k) +
    if i = 0 then defect m s x ^ (m+1) else 0

def hermite (m : ℕ) (s : Nodes n q) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, weight m s i x * jet m f (s i) x

def cost (m : ℕ) (s : Nodes n q) (x : Space n) : ℝ :=
  ∑ i, |weight m s i x| * ‖x - s i‖ ^ (m+1)

theorem main : ∀ (n q m : ℕ) (D : Set (Space n)) (A : Set (Nodes n q)),
    IsCompact D → D.Nonempty → Convex ℝ D → IsCompact A → A.Nonempty →
    (∀ s ∈ A, Function.Injective s ∧ ∀ i, s i ∈ D) →
    ∃ s ∈ A, ∃ R : ℝ, (∀ x ∈ D, cost m s x ≤ R) ∧
      (∀ t ∈ A, ∃ y ∈ D, R ≤ cost m t y) ∧
      ∀ (f : Space n → ℝ) (M : ℝ), 0 ≤ M → ContDiff ℝ (m+1 : ℕ) f →
        (∀ x ∈ D, ‖iteratedFDeriv ℝ (m+1) f x‖ ≤ M) →
        (∀ i, (fun x => hermite m s f x - jet m f (s i) x)
          =O[𝓝 (s i)] (fun x => ‖x - s i‖ ^ (m+1))) ∧
        ∀ x ∈ D, |f x - hermite m s f x| ≤ M / (m+1).factorial * R := by sorry

end
end OMA.S_mo_254572_c2
