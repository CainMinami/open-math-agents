-- corrects: mo-288295
import Mathlib

/-!
MathOverflow 288295 的两个问题。结论对所有两两不同的点成立，包含一般位置。
按排列计算负的总平方距离，依次检查其带符号幂和。至多检查 p! 项，
第一个非零项的下标就是所求阶数。第二问允许整数指数，取右极限。
-/
namespace OMA.S_mo_288295_c2

open Filter Topology
noncomputable section

variable {d p : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d))

def kernel (l : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => Real.exp (l * (-‖x i - x j‖ ^ 2))

def rate (σ : Equiv.Perm (Fin p)) : ℝ :=
  ∑ i, -‖x (σ i) - x i‖ ^ 2

def moment (n : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) * (rate x σ) ^ n

theorem main : ∀ (d p : ℕ), 2 ≤ p → ∀ x : Fin p → EuclideanSpace ℝ (Fin d),
    Function.Injective x →
    (∃ k : ℕ, k < p.factorial ∧ IsLeast {n | moment x n ≠ 0} k ∧
      IsLeast {n | iteratedDeriv n (fun l => (kernel x l).det) 0 ≠ 0} k) ∧
    (∃ (t : ℤ) (L : Matrix (Fin p) (Fin p) ℝ), L ≠ 0 ∧
      Tendsto (fun l : ℝ => l ^ t • (kernel x l)⁻¹) (𝓝[>] 0) (𝓝 L)) := by
  sorry

end
end OMA.S_mo_288295_c2
