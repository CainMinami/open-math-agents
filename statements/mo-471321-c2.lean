-- corrects: mo-471321
import Mathlib

namespace OMA.S_mo_471321_c2

open Finset

def energy {n : ℕ} (v : Fin n → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

noncomputable def projection {n : ℕ} (y : Fin n → ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ i, (v i : ℝ) * y i

noncomputable def digits (m : ℕ) := Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m : ℤ)

noncomputable def sphere (n m : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => digits m).filter fun v => energy v = m

def period (n m : ℕ) := n * m + m + 1

noncomputable def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- 一维指数和的离散 Fourier 变换。 -/
noncomputable def spectrum {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (z : ℂ) : ℂ :=
  let N := period n m
  let w := root N
  ∑ k ∈ range N, (w ^ m)⁻¹ ^ k *
    ∏ i, ∑ a ∈ digits m, (w ^ (a.natAbs ^ 2)) ^ k *
      Complex.exp (z * ((a : ℂ) * (y i : ℂ)))

/-- 投影的整个复矩母函数。在 z = it 处即为确定分布的特征函数。 -/
theorem main : ∀ (n m : ℕ) (y : Fin n → ℝ), (∃ v : Fin n → ℤ, energy v = m) →
    (∀ v : Fin n → ℤ, v ∈ sphere n m ↔ energy v = m) ∧
    spectrum m y 0 ≠ 0 ∧
    ∀ z : ℂ, (∑ v ∈ sphere n m, Complex.exp (z * (projection y v : ℂ))) /
      ((sphere n m).card : ℂ) = spectrum m y z / spectrum m y 0 := by sorry

end OMA.S_mo_471321_c2
