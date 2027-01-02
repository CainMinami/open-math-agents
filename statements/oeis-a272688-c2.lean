-- corrects: oeis-a272688
import Mathlib
/-
改编自 The Omega Institute 的 trureturing，按 Apache-2.0 授权。
https://github.com/the-omega-institute/trureturing/blob/a80e893e7d2127d2ec86ac724d290dfcbf6758ce/D5/S3/HomologicalAlgebra/HigherAntibracketCoefficients.lean
本版拆分定义与证明，调整导入、命名空间及定理入口。
https://oeis.org/A272688 对应对角项 x_n^n = (-1)^n n! c_n^n。
下文用原文定理 6.4 的算子刻画给出猜想 2.4 的全部系数。
许可全文附在配套证明中。
-/
namespace OMA.S_oeis_a272688_c2
open Polynomial Finset

/-- `Φ^{m,i}`: the linear endomorphism of `ℚ[x]` sending `x^i` to `x^{m-i}/(m-i)!` and every
other monomial to `0`. -/
noncomputable def phi (m i : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (lcoeff ℚ i).smulRight ((1 / ((m - i).factorial : ℚ)) • (X : ℚ[X]) ^ (m - i))

/-- The higher Koszul bracket `Φ^m = ∑_{i=1}^m (-1)^{m-i} Φ^{m,i}`. -/
noncomputable def koszul (m : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  ∑ i ∈ Icc 1 m, ((-1 : ℚ) ^ (m - i)) • phi m i

/-- `ρ_k(Ψ) = (x^k/k! − x^{k+1}∂/(k+1)!) ∘ Ψ − Ψ ∘ (x ∂^{k+1}/(k+1)!)`. -/
noncomputable def rho (k : ℕ) (Ψ : ℚ[X] →ₗ[ℚ] ℚ[X]) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  ((1 / (k.factorial : ℚ)) • LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ k) -
      (1 / ((k + 1).factorial : ℚ)) •
        (LinearMap.mulLeft ℚ ((X : ℚ[X]) ^ (k + 1)) ∘ₗ derivative)) ∘ₗ Ψ -
    Ψ ∘ₗ ((1 / ((k + 1).factorial : ℚ)) •
      (LinearMap.mulLeft ℚ (X : ℚ[X]) ∘ₗ derivative ^ (k + 1)))

/-- The coefficient conjectured by Manetti and Ricciardi (arXiv:1509.09032, Conjecture 2.4). -/
def formula (n i : ℕ) : ℚ :=
  (-1) ^ n * (∏ j ∈ Icc 2 i, (((n : ℚ) * ((n : ℚ) - 1) - ((j : ℚ) - 1) * ((j : ℚ) - 2)) / 2)) /
    ∑ h ∈ Icc 2 n, (h : ℚ) *
      (∏ j ∈ Icc 2 h, (((n : ℚ) * ((n : ℚ) - 1) - ((j : ℚ) - 1) * ((j : ℚ) - 2)) / 2)) *
      ∏ j ∈ Icc h (n - 1), ((1 - (j : ℚ)) * ((j : ℚ) + 2)) / 2

/-- The conjecture of Manetti and Ricciardi (arXiv:1509.09032, Conjecture 2.4), stated through
the identity `Φ^{n+1} = (c_1 ρ_1^n + c_2 ρ_1^{n-2} ρ_2 + ⋯ + c_n ρ_n) Φ^1` of their Theorem 6.4 in
`End_ℚ(ℚ[x])`: for every `n ≥ 2` a sequence `c` satisfies it exactly when `c_i` is the printed
expression for `1 ≤ i ≤ n`; for `n = 1` exactly when `c_1 = -1`; and every solution satisfies
`(-1)^n c_i > 0` for `1 ≤ i ≤ n`. -/
theorem main :
  (∀ n ≥ 2, ∀ c : ℕ → ℚ,
      koszul (n + 1) = ∑ i ∈ Icc 1 n, c i • (rho 1)^[n - i] (rho i (koszul 1)) ↔
        ∀ i ∈ Icc 1 n, c i = formula n i) ∧
    (∀ c : ℕ → ℚ,
      koszul (1 + 1) = ∑ i ∈ Icc 1 1, c i • (rho 1)^[1 - i] (rho i (koszul 1)) ↔ c 1 = -1) ∧
    ∀ n ≥ 1, ∀ c : ℕ → ℚ,
      koszul (n + 1) = ∑ i ∈ Icc 1 n, c i • (rho 1)^[n - i] (rho i (koszul 1)) →
        ∀ i ∈ Icc 1 n, 0 < (-1) ^ n * c i
  := by sorry

end OMA.S_oeis_a272688_c2
