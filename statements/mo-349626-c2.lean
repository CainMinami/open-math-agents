-- corrects: mo-349626
import Mathlib

/-!
原题 https://mathoverflow.net/questions/349626
给出反例。每一级都由闭正方形（拓扑闭圆盘）嵌入，故亏格为零且只有一个边界分支。
用开性判据指定 Top 中的直极限。曲面采用闭上半平面中的相对开矩形邻域基，
允许中心在边界上。有限穿孔允许删去边界点和内部点。
-/

namespace OMA.S_mo_349626_c2
open Set Topology

abbrev Plane := ℝ × ℝ
abbrev Disk := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

def box (p : Plane) (r : ℝ) : Set Plane :=
  Metric.ball p r ∩ {q | 0 ≤ q.2}

def Surface (M : Type) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∀ U ∈ 𝓝 x, ∃ (p : Plane) (r : ℝ) (f : ↥(box p r) → M),
    0 < r ∧ 0 ≤ p.2 ∧ IsEmbedding f ∧
    (∃ h : p ∈ box p r, f ⟨p,h⟩ = x) ∧ range f ∈ 𝓝 x ∧ range f ⊆ U

theorem main :
    ∃ S : Set Plane, Surface S ∧
      (∃ e : ℕ → Disk → S, (∀ n, IsEmbedding (e n)) ∧
        Monotone (fun n => range (e n)) ∧ (⋃ n, range (e n)) = univ ∧
        ∀ U : Set S, IsOpen U ↔ ∀ n, IsOpen (e n ⁻¹' U)) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [FirstCountableTopology M],
        Surface M → ∀ F : Set M, F.Finite → IsEmpty (S ≃ₜ ↥(Fᶜ)) := by sorry

end OMA.S_mo_349626_c2
