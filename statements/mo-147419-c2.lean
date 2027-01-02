-- corrects: mo-147419
import Mathlib

/-!
# 循环矩阵的复高斯对角缩放矩
John Stark, https://mathoverflow.net/questions/147419
高斯模型沿用 mo-147419。下标按模 d 运算，c 是循环 Toeplitz 矩阵的第一列。
𝓕 c 给出按 Fourier 频率排列的特征值。公式保留频率标签。
在频域对 diag(λ) G diag(X) F 取幂，再对多项式的各单项式施加阶乘权重。
每个多重指数只需处理一次。所有对角元共享同一个标量，包括零阶矩。
-/

namespace OMA.S_mo_147419_c2
open MeasureTheory ProbabilityTheory MvPolynomial ZMod
noncomputable section

abbrev Samples (d : ℕ) := (ZMod d × Fin 2) → ℝ

def sampleMeasure (d : ℕ) [NeZero d] (v : NNReal) : Measure (Samples d) :=
  Measure.pi (fun _ : ZMod d × Fin 2 => gaussianReal 0 (v / 2))

def z (d : ℕ) (x : Samples d) (i : ZMod d) : ℂ := Complex.mk (x (i, 0)) (x (i, 1))

abbrev Mat (d : ℕ) := Matrix (ZMod d) (ZMod d) ℂ

def scaled (d : ℕ) (T : Mat d) (x : Samples d) : Mat d :=
  fun i j => star (z d x i) * T i j * z d x j

def fourierBasis (d : ℕ) [NeZero d] : Mat d :=
  fun i r => stdAddChar (i * r)

def fourierInverse (d : ℕ) [NeZero d] : Mat d :=
  fun r i => (d : ℂ)⁻¹ * stdAddChar (-(i * r))

def spectralMoment {d : ℕ} [NeZero d] (eigs : ZMod d → ℂ) (k : ℕ) (v : NNReal) : ℂ :=
  let F := (fourierBasis d).map (C : ℂ →+* MvPolynomial (ZMod d) ℂ)
  let G := (fourierInverse d).map (C : ℂ →+* MvPolynomial (ZMod d) ℂ)
  let B := Matrix.diagonal (fun r => C (eigs r)) * G * Matrix.diagonal X * F
  let p := (F * B ^ k * G) 0 0
  ∑ m ∈ p.support, coeff m p * ∏ i, ((m i).factorial : ℂ) * ((v : ℝ) : ℂ) ^ m i

theorem main : ∀ (d : ℕ) [NeZero d] (k : ℕ) (c : ZMod d → ℂ)
    (v : NNReal) (i j : ZMod d),
    integral (sampleMeasure d v) (fun x => ((scaled d (fun a b => c (a - b)) x) ^ k) i j) =
      if i = j then spectralMoment (𝓕 c) k v else 0 := by sorry

end
end OMA.S_mo_147419_c2
