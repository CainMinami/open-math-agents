-- corrects: mo-263439
import Mathlib

/-!
MathOverflow 263439 (https://mathoverflow.net/questions/263439).

采用任意有限变量 Tate 代数的商来表示一般的 k-affinoid 代数。
商拓扑中，零点的邻域含有某个 Gauss 范数球的像。幂有界等价于各次幂
可以选取 Gauss 范数一致有界的代表元。由于 L 是群，对每个元素要求
共轭矩阵的所有条目幂有界，也同时对其逆矩阵提出了相同要求。
-/

namespace OMA.S_mo_263439_c2

open MvPowerSeries

variable (k σ : Type) [NontriviallyNormedField k] [IsUltrametricDist k]

/-- 单位多圆盘上的受限幂级数环。 -/
abbrev Tate := ↥(IsRestricted.subring (R := k) (fun _ : σ => (1 : ℝ)))

variable {k σ}

/-- 由 Gauss 范数给出的商拓扑。 -/
abbrev affinoidTopology (I : Ideal (Tate k σ)) : TopologicalSpace (Tate k σ ⧸ I) :=
  TopologicalSpace.generateFrom {U | ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧
    ∀ f : Tate k σ, (∀ d, ‖coeff d f.val‖ < ε) → x + Ideal.Quotient.mk I f ∈ U}

/-- 商代数中幂有界元素，即 A⁰ 的成员条件。 -/
def PowerBounded (I : Ideal (Tate k σ)) (x : Tate k σ ⧸ I) : Prop :=
  ∃ B : ℝ, ∀ m : ℕ, ∃ f : Tate k σ,
    Ideal.Quotient.mk I f = x ^ m ∧ ∀ d, ‖coeff d f.val‖ ≤ B

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [NontriviallyNormedField k]
    [NormedAlgebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsUltrametricDist k]
    (σ : Type) [Finite σ] (I : Ideal (Tate k σ)) (n : ℕ),
    letI := affinoidTopology I
    ∀ L : Subgroup (Matrix.GeneralLinearGroup (Fin n) (Tate k σ ⧸ I)),
      IsCompact (L : Set (Matrix.GeneralLinearGroup (Fin n) (Tate k σ ⧸ I))) →
      ∃ g : Matrix.GeneralLinearGroup (Fin n) (Tate k σ ⧸ I),
        ∀ h ∈ L, ∀ i j, PowerBounded I ((g * h * g⁻¹).val i j) := by sorry

end OMA.S_mo_263439_c2
