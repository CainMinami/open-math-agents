-- corrects: mo-292011
import Mathlib

namespace OMA.S_mo_292011_c2

/-!
https://mathoverflow.net/questions/292011
原帖 Conjecture 的公式 (3) 明确要求同一个 C 适用于所有维数、子空间和半径。
这里采用附录 (4)–(5) 的周期计数，取半开基本域以使每个周期类只计一次。
线性无关保证系数与投影点一一对应，Gram 行列式的平方根给出体积。
一般实标架用扩张平行体的极限，在两密度存在时比较它们。
-/

open Filter
open scoped Topology

def point {m n : ℕ} (v : Fin m → Fin n → ℝ) (s : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, s j * v j i

def images {m n : ℕ} (v : Fin m → Fin n → ℝ) (a R : ℝ) : Set (Fin m → ℝ) :=
  {s | (∀ j, 0 ≤ s j ∧ s j < R) ∧ ∃ z : Fin n → ℤ,
    (∀ j, ∑ i, ((z i : ℝ) - point v s i) * v j i = 0) ∧
    ∑ i, ((z i : ℝ) - point v s i)^2 ≤ a^2}

noncomputable def cellVolume {m n : ℕ} (v : Fin m → Fin n → ℝ) : ℝ :=
  Real.sqrt (Matrix.det (fun j k : Fin m => ∑ i, v j i * v k i))

def integralFrame {m n : ℕ} (v : Fin m → Fin n → ℝ) : Prop :=
  ∀ j i, ∃ z : ℤ, v j i = z

def hasDensity {m n : ℕ} (v : Fin m → Fin n → ℝ) (a d : ℝ) : Prop := by
  classical
  exact if integralFrame v then (images v a 1).Finite ∧ d = (images v a 1).ncard / cellVolume v
    else (∀ k : ℕ, (images v a (k+1)).Finite) ∧ Tendsto (fun k : ℕ => ((images v a (k+1)).ncard : ℝ) /
      ((k+1 : ℝ)^m * cellVolume v)) atTop (𝓝 d)

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 1 ≤ m → m < n →
    ∀ (v : Fin m → Fin n → ℝ), LinearIndependent ℝ v →
    ∀ a : ℝ, 0 ≤ a → ∀ d d₀ : ℝ, hasDensity v a d → hasDensity v 0 d₀ →
    d - d₀ ≤ (C * a^2 / (n-m : ℝ)) ^ ((n-m : ℝ)/2) := by
  sorry

end OMA.S_mo_292011_c2

