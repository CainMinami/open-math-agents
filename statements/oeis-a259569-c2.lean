-- corrects: oeis-a259569
import Mathlib

/-!
OEIS A259569，Kevin J. Gomez 的行多项式猜想。
用支撑超平面上所有生成点的下标集表示面。有限点集的凸包与支撑
超平面的交恰为这些取等点的凸包，所以此表示唯一。面的仿射维数
等于在其生成点上取常值的线性泛函空间的余维（方向空间的零化子）。
-/
namespace OMA.S_oeis_a259569_c2

open Polynomial
noncomputable section
abbrev I (n : ℕ) := Fin (n + 1)
abbrev V (n : ℕ) := I n → ℝ
variable {n : ℕ}

/-- i ≠ j 时，恰在 i 处为 2，在 j 处为 0，其余为 1。 -/
def vertex (i j : I n) : V n := 1 + Pi.single i 1 - Pi.single j 1

def poly (n : ℕ) : Set (V n) :=
  convexHull ℝ {x | ∃ i j : I n, i ≠ j ∧ x = vertex i j}

/-- 非空面的生成点，允许整个多面体。 -/
def Face (F : Set (I n × I n)) : Prop :=
  F.Nonempty ∧ ∃ (w : V n) (b : ℝ), (∀ x ∈ poly n, w ⬝ᵥ x ≤ b) ∧
    ∀ i j, (i,j) ∈ F ↔ i ≠ j ∧ w ⬝ᵥ vertex i j = b

def normals (F : Set (I n × I n)) : Submodule ℝ (V n) where
  carrier := {w | ∀ p ∈ F, ∀ q ∈ F, w ⬝ᵥ vertex p.1 p.2 = w ⬝ᵥ vertex q.1 q.2}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv p hp q hq
    rw [add_dotProduct, add_dotProduct, hu p hp q hq, hv p hp q hq]
  smul_mem' := by
    intro a u hu p hp q hq
    rw [smul_dotProduct, smul_dotProduct, hu p hp q hq]

def T (n k : ℕ) : ℕ :=
  if n = 0 then if k = 0 then 1 else 0
  else Nat.card {F : Set (I n × I n) // Face F ∧
    n + 1 - Module.finrank ℝ (normals F) = k}

theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, C (T n k : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by sorry

end
end OMA.S_oeis_a259569_c2
