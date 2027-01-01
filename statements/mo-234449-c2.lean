-- corrects: mo-234449
import Mathlib

/-!
https://mathoverflow.net/questions/234449

任意正参数上不存在通用的内部解公式，因为有一整片参数区域无内部解。
另给出原迭代稳定收敛的充分条件。唯一性覆盖整个开单位立方体。
-/
namespace OMA.S_mo_234449_c2
open Filter Topology
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ

def step (v a b : ℝ) : ℝ :=
  (1 + b - Real.sqrt (a * b) * Real.sqrt v) /
    (1 + Real.sqrt (b / a) * Real.sqrt v)

def F (v x : Triple) : Triple :=
  (step v.1 x.2.1 x.2.2,
   step v.2.1 x.1 (1 - x.2.2),
   step v.2.2 (1 - x.1) (1 - x.2.1))

def cube (s : Set ℝ) : Set Triple := s ×ˢ (s ×ˢ s)

def box : Set Triple := cube (Set.Icc 0.48 0.52)

theorem main :
    (∀ v ∈ cube (Set.Ioc 0 0.01), ¬ ∃ x ∈ cube (Set.Ioo 0 1), F v x = x) ∧
    (∀ v ∈ cube (Set.Icc 0.99 1.01),
      Set.MapsTo (F v) box box ∧
      (∀ x ∈ box, ∀ y ∈ box, dist (F v x) (F v y) ≤ (1 / 2 : ℝ) * dist x y) ∧
      ∃ p ∈ box, F v p = p ∧ (∀ q ∈ cube (Set.Ioo 0 1), F v q = q → q = p) ∧
        ∀ x ∈ box, Tendsto (fun n : ℕ => (F v)^[n] x) atTop (𝓝 p)) := by sorry

end
end OMA.S_mo_234449_c2
