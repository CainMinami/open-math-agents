-- corrects: mo-334778
import Mathlib

/-!
原题 https://mathoverflow.net/questions/334778

取起点 i 和 k - 1 个中间点，最后回到 i。两个列表逐项配对给出
恰好 k 条有向边。每条边只需一个起点权重和一个由上三角相位
确定的等比因子。公比为 1 的非对角项也取 M。
-/

namespace OMA.S_mo_334778_c2

noncomputable def phaseMatrix (N M : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal β * Matrix.of (fun i j =>
    ∑ m ∈ Finset.range M, Complex.exp (-(m : ℂ) * Complex.I * Real.pi * θ i j))

noncomputable def edge {N : ℕ} (M : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ)
    (i j : Fin N) : ℂ :=
  let q := Complex.exp (-Complex.I * Real.pi * θ (min i j) (max i j))
  β i * (if i = j ∨ q = 1 then (M : ℂ) else (q ^ M - 1) / (q - 1))

theorem main : ∀ (N M k : ℕ) (β : Fin N → ℂ) (θ : Fin N → Fin N → ℝ),
    1 ≤ k → (∀ i j, θ i j = θ j i) → (∀ i, θ i i = 0) →
    (phaseMatrix N M β θ ^ k).trace =
      ∑ i : Fin N, ∑ v : Fin (k - 1) → Fin N,
        let l := List.ofFn v
        (List.zipWith (edge M β θ) (i :: l) (l ++ [i])).prod := by
  sorry

end OMA.S_mo_334778_c2
