-- corrects: mo-324303
import Mathlib

namespace OMA.S_mo_324303_c2

open Set Metric
open scoped ContDiff
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)

def B (r : ℝ) : Set E := ball 0 r

def omegaStd (u v : E) : ℝ :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

/-- 开球上的光滑辛嵌入。函数在球外的取值无关。 -/
def SympEmb (r : ℝ) (g : E → E) : Prop :=
  MapsTo g (B r) (B 1) ∧ Topology.IsEmbedding ((B r).domRestrict g) ∧
  ContDiffOn ℝ ∞ g (B r) ∧
  ∀ x ∈ B r, ∀ u v : E, omegaStd (fderiv ℝ g x u) (fderiv ℝ g x v) = omegaStd u v

/-- 单位开球的自微分同胚，无须保辛。 -/
def AmbientDiff (φ : E → E) : Prop :=
  ∃ ψ : E → E, MapsTo φ (B 1) (B 1) ∧ MapsTo ψ (B 1) (B 1) ∧
    LeftInvOn ψ φ (B 1) ∧ RightInvOn ψ φ (B 1) ∧
    ContDiffOn ℝ ∞ φ (B 1) ∧ ContDiffOn ℝ ∞ ψ (B 1)

def Packing {n : ℕ} (r : ℝ) (g : Fin n → E → E) : Prop :=
  (∀ i, SympEmb r (g i)) ∧ Pairwise (fun i j => Disjoint (g i '' B r) (g j '' B r))

/-- MathOverflow 324303。采用开球约定，不要求嵌入延拓到闭球后仍取值于
单位开球。单球和有序有限族的传递性都不成立，即使每组内的像两两不交。 -/
theorem main :
    (¬ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ g h : E → E, SympEmb r g → SympEmb r h →
      ∃ φ, AmbientDiff φ ∧ EqOn (φ ∘ g) h (B r)) ∧
    (¬ ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ g h : Fin n → E → E,
      Packing r g → Packing r h →
      ∃ φ, AmbientDiff φ ∧ ∀ i, EqOn (φ ∘ g i) (h i) (B r)) := by
  sorry

end
end OMA.S_mo_324303_c2
