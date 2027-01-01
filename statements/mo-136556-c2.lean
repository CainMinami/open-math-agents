-- corrects: mo-136556
import Mathlib

/-!
以两个 ℓ² 的副本分别表示 V 和 H，J 给出两者之间的嵌入。
试验向量按每组 false、true 的顺序排列，在 H 中正交且等长，
在 V 与 H 中的线性张成都稠密。这里不假设 V 中的 Schauder 收敛。
固定 A = 0、零初值、T = 1 和同一个常值外力。
-/
namespace OMA.S_mo_136556_c2
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
abbrev I := ℕ × Bool
abbrev E := lp (fun _ : I => ℝ) 2
abbrev D := E →L[ℝ] ℝ
def pivot (J : E →L[ℝ] E) (x : E) : D := (innerSL ℝ x).comp J
def first (m : ℕ) : Finset I :=
  ((Finset.range (m+1)).product Finset.univ).filter
    fun i => 2*i.1 + (if i.2 then 1 else 0) < m
def trial (b : I → E) (m : ℕ) := Submodule.span ℝ (b '' (first m : Set I))
def μ := volume.restrict (Set.Ioo (0:ℝ) 1)

theorem main :
    ∃ (J : E →L[ℝ] E) (b : I → E) (P : ℕ → E → E)
      (A : E →L[ℝ] D) (f : D) (u d : ℕ → ℝ → E),
    Function.Injective J ∧ DenseRange J ∧ ¬ IsCompactOperator J ∧
    (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ ∧
    (Submodule.span ℝ (Set.range (J ∘ b))).topologicalClosure = ⊤ ∧
    (∀ i j, ⟪J (b i), J (b j)⟫ = if i = j then 2 else 0) ∧
    (∀ m x, P m x ∈ trial b m ∧
      ∀ v ∈ trial b m, ⟪J (P m x) - x, J v⟫ = 0) ∧
    (∀ C : ℝ, ∃ m x, C * ‖x‖ < ‖P m (J x)‖) ∧
    A = 0 ∧ MemLp (fun _ : ℝ => f) 2 μ ∧
    (∀ m, u m 0 = 0 ∧ MemLp (u m) 2 μ ∧ MemLp (fun t => pivot J (J (d m t))) 2 μ ∧
      ∀ t : ℝ, u m t ∈ trial b m ∧ d m t ∈ trial b m ∧
        HasDerivAt (u m) (d m t) t ∧
        ∀ v ∈ trial b m, pivot J (J (d m t)) v + A (u m t) v = f v) ∧
    ∀ C : ℝ, ∃ m, C < ∫ t, ‖pivot J (J (d m t))‖ ^ 2 ∂μ := by sorry
end
end OMA.S_mo_136556_c2
