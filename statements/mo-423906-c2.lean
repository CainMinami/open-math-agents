-- corrects: mo-423906
import Mathlib

/-!
MathOverflow 423906，采用原题的方差 1/d 和未归一化的迹。
在标准高斯的有限乘积空间上把每个坐标除以 √d，得到所需的独立同分布矩阵。
第一个期望趋于正无穷，减去 d 后趋于 1。第二个期望本身趋于 1。
https://mathoverflow.net/questions/423906
-/

namespace OMA.S_mo_423906_c2

open MeasureTheory ProbabilityTheory Matrix Filter Topology
noncomputable section

def law (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi (fun _ => Measure.pi (fun _ => gaussianReal 0 1))

def X {n d : ℕ} (z : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j => z i j / Real.sqrt d

def S {n d : ℕ} (z : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ((X z)ᵀ * X z)

def T {n d : ℕ} (z : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  NormedSpace.exp (S z)

def meanT (n d : ℕ) : ℝ := ∫ z, (T z).trace ∂law n d

def meanTS (n d : ℕ) : ℝ := ∫ z, (T z * S z).trace ∂law n d

theorem main : ∀ (n d : ℕ → ℕ) (γ : ℝ), 0 < γ →
    Tendsto n atTop atTop → Tendsto d atTop atTop →
    Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 γ) →
    Tendsto (fun k => meanT (n k) (d k)) atTop atTop ∧
    Tendsto (fun k => meanT (n k) (d k) - d k) atTop (𝓝 1) ∧
    Tendsto (fun k => meanTS (n k) (d k)) atTop (𝓝 1) := by sorry

end
end OMA.S_mo_423906_c2
