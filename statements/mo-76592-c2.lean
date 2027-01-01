-- corrects: mo-76592
import Mathlib

/-!
MathOverflow 76592. 原题的二维核使用角频率，一维例子则将频率乘以 2π/N。
第一项保留二维原式在 Nξ 附近的相位偏差。第二项给出按一维约定
归一化后的峰值下界，在半径 1/(4π) 内至少为截断格点数的一半。
第三项给出原式在其自然峰值中心 2πξ 附近的下界。这里使用 ℓ¹ 距离。
任意整数平面加法子群均适用，包括所有满秩子格。
-/

namespace OMA.S_mo_76592_c2
noncomputable section

def truncated (Λ : AddSubgroup (ℤ × ℤ)) (N : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (0 : ℤ) N) ×ˢ (Finset.Icc (0 : ℤ) N)).filter (· ∈ Λ)

def pairing (w : ℝ × ℝ) (v : ℤ × ℤ) : ℝ := w.1 * v.1 + w.2 * v.2

def dual (Λ : AddSubgroup (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  {ξ | ∀ v ∈ Λ, ∃ k : ℤ, pairing ξ v = k}

def kernel (Λ : AddSubgroup (ℤ × ℤ)) (N : ℕ) (w : ℝ × ℝ) : ℂ :=
  ∑ v ∈ truncated Λ N, Complex.exp (Complex.I * (pairing w v : ℂ))

def gap (x y : ℝ × ℝ) : ℝ := |x.1 - y.1| + |x.2 - y.2|

open Real in
theorem main : ∀ (Λ : AddSubgroup (ℤ × ℤ)) (N : ℕ), 0 < N →
    ∀ ξ ∈ dual Λ, ∀ (w : ℝ × ℝ) (r : ℝ), gap w ((N : ℝ) • ξ) ≤ r →
    (∑ v ∈ truncated Λ N, Real.cos (N * pairing ξ v)) -
        (truncated Λ N).card * (N * r) ≤ ‖kernel Λ N w‖ ∧
    (truncated Λ N).card * (1 - 2 * π * r) ≤
        ‖kernel Λ N ((2 * π / N) • w)‖ ∧
    (truncated Λ N).card * (1 - N * gap w ((2 * π) • ξ)) ≤
        ‖kernel Λ N w‖ := by sorry

end
end OMA.S_mo_76592_c2
