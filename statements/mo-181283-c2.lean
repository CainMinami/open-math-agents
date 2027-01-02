-- corrects: mo-181283
import Mathlib

/-!
平坦环面上有限 Fourier 和的仿射消元。令 zᵢ = exp(I xᵢ)，选择实余弦、正弦系数 a,b。
复环面上的 Laurent 多项式取值为 2T，对数坐标导数为实偏导数的 2/I 倍。
在固定频率球面上对每对 ±k 取一个代表，就得到相应的 Laplacian 特征空间。
允许任意整数频率还覆盖了不同特征值的有限叠加。
-/
namespace OMA.S_mo_181283_c2

noncomputable section

def mode {n : ℕ} (k : Fin n → ℤ) (z : Fin n → ℂ) : ℂ :=
  ∏ i, z i ^ k i

def singular {n m : ℕ} (k : Fin m → Fin n → ℤ)
    (c : Bool × Fin m → ℂ) (z : Fin n → ℂ) : Prop :=
  (∀ i, z i ≠ 0) ∧
  (∑ j, ((c (false,j) - Complex.I * c (true,j)) * mode (k j) z +
    (c (false,j) + Complex.I * c (true,j)) * (mode (k j) z)⁻¹)) = 0 ∧
  ∀ i, (∑ j, (k j i : ℂ) * ((c (false,j) - Complex.I * c (true,j)) * mode (k j) z -
    (c (false,j) + Complex.I * c (true,j)) * (mode (k j) z)⁻¹)) = 0

def phase {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (k i : ℝ) * x i

def T {n m : ℕ} (k : Fin m → Fin n → ℤ) (c : Bool × Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (c (false,j) * Real.cos (phase (k j) x) + c (true,j) * Real.sin (phase (k j) x))

def partialT {n m : ℕ} (k : Fin m → Fin n → ℤ) (c : Bool × Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (k j i : ℝ) * (c (true,j) * Real.cos (phase (k j) x) -
    c (false,j) * Real.sin (phase (k j) x))

theorem main : ∀ (n m : ℕ), 0 < m → ∀ k : Fin m → Fin n → ℤ,
    ∃ P : MvPolynomial (Bool × Fin m) ℚ, P ≠ 0 ∧
      (∀ c : Bool × Fin m → ℂ, MvPolynomial.aeval c P ≠ 0 →
        ¬ ∃ z, singular k c z) ∧
      ∀ c : Bool × Fin m → ℝ, MvPolynomial.aeval (fun j => (c j : ℂ)) P ≠ 0 →
        ¬ ∃ x, T k c x = 0 ∧ ∀ i, partialT k c x i = 0 := by
  sorry

end
end OMA.S_mo_181283_c2
