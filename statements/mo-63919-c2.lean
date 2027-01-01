-- corrects: mo-63919
import Mathlib

/-!
用无序指标对记录对称矩阵的独立系数。正定性按实二次型定义。
对每个维数，有限计数给出体积常数的双边估计，且两界之比趋于一。
-/
namespace OMA.S_mo_63919_c2

open MeasureTheory Filter

abbrev Coord (d : ℕ) := Sym2 (Fin d)

def dim (d : ℕ) := Nat.choose (d + 1) 2

noncomputable def quad {d : ℕ} (a : Coord d → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, a s(i, j) * v i * v j

def region (d : ℕ) (r : ℝ) : Set (Coord d → ℝ) :=
  {a | (∀ k, |a k| ≤ r) ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < quad a v}

def points (d N : ℕ) : Set (Coord d → ℤ) :=
  {z | (fun k => (z k : ℝ)) ∈ region d N}

noncomputable def alpha (d N : ℕ) := Nat.card (points d N)

noncomputable def c (d : ℕ) := volume.real (region d 1)

theorem main : ∀ d : ℕ, 2 ≤ d →
    0 < c d ∧ c d ≤ (2 : ℝ) ^ dim d ∧
    Tendsto (fun N : ℕ => (alpha d N : ℝ) / (N : ℝ) ^ dim d) atTop (nhds (c d)) ∧
    ∀ N : ℕ, d + 1 < N →
      (alpha d N : ℝ) / ((N : ℝ) + (d + 1 : ℝ)) ^ dim d ≤ c d ∧
      c d ≤ (alpha d N : ℝ) / ((N : ℝ) - (d + 1 : ℝ)) ^ dim d := by
  sorry

end OMA.S_mo_63919_c2
