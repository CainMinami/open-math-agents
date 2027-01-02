-- corrects: mo-469967
import Mathlib

/-!
# 混合权 Petersson 内积的 Atkin–Lehner 消失判据

https://mathoverflow.net/questions/469967

原题询问充分条件。取 N = N' = 4M，M 为奇数，f 的特征平凡。
在 4 处取 Atkin–Lehner 代表元 [4b, -1; 4(1+4b), -4]，其中 M ∣ 1+4b。
它作用为 δ_b W₄，其中 W₄ z = -1/(4z)。在 M = 1 时得到通常的 Fricke 判据。
若 f 和 g 在此处的符号不同，则混合权周期消失。半整数权的归一化由
Jacobi theta 确定。此判据不涉及对一般 Rankin–Selberg 级数的解析延拓猜想。

Γ₁(4) 与 Γ₀(4M) 的交在上半平面上给出 Γ₀(4M) 的有效作用：
对角元同余于 1 或同余于 -1，取正负号中唯一的前者，避免 -I 的平凡作用。
volume 是 Mathlib 上半平面的双曲面积 dx dy / y²。采用对第一项线性的约定。
-/

namespace OMA.S_mo_469967_c2

open MeasureTheory UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate

noncomputable section

def level (M : ℕ) : Subgroup (Gamma1 4) :=
  (Gamma0 (4 * M)).comap (Gamma1 4).subtype

def delta (b : ℤ) : Gamma1 4 :=
  ⟨⟨!![1, b; 4, 1 + 4 * b], by simp [Matrix.det_fin_two]; ring⟩, by
    apply (Gamma1_mem 4 _).mpr
    have h : (4 : ZMod 4) = 0 := by decide
    simp [h]⟩

def fricke : SL(2, ℝ) :=
  ⟨!![0, -(1/2); 2, 0], by norm_num [Matrix.det_fin_two]⟩

def W (b : ℤ) (z : ℍ) : ℍ := delta b • (fricke • z)

/-- Mathlib 的 jacobiTheta 以 πi 为指数系数，故取自变量 2z。 -/
def theta (z : ℍ) : ℂ :=
  (↑(z.im ^ (1/4 : ℝ)) : ℂ) * jacobiTheta (2 * (z : ℂ))

def root (z : ℍ) : ℂ := (-Complex.I * (2 * (z : ℂ))) ^ (1/2 : ℂ)

def phase (z : ℍ) : ℂ := root z / ↑‖root z‖

/-- 权 k 的 Maass 方程，使用酉归一化的 Δₖ，且在各尖点至多多项式增长。 -/
def Maass (k : ℝ) (u : ℍ → ℂ) : Prop :=
  let U := fun z : ℂ => u (ofComplex z)
  let X := fun z : ℂ => fderiv ℝ U z 1
  let Y := fun z : ℂ => fderiv ℝ U z Complex.I
  u ≠ 0 ∧ ContDiffOn ℝ ⊤ U {z | 0 < z.im} ∧
  (∃ eig : ℂ, ∀ z : ℍ,
    -(z.im : ℂ)^2 * (fderiv ℝ X (z : ℂ) 1 + fderiv ℝ Y (z : ℂ) Complex.I) +
      Complex.I * k * z.im * X z = eig * u z) ∧
  ∀ A : SL(2, ℤ), ∃ C : ℝ, ∃ n : ℕ, ∀ z : ℍ, 1 ≤ z.im →
    ‖u (A • z)‖ ≤ C * z.im ^ n

/-- 平凡特征的权零 Hecke–Maass 形式，Hecke 算子在不整除级的素数处取值。 -/
def HeckeMaass (N : ℕ) (f : ℍ → ℂ) : Prop :=
  Maass 0 f ∧ (∀ A : Gamma0 N, ∀ z : ℍ, f (A • z) = f z) ∧
  ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ a : ℂ, ∀ z : ℍ,
    f (ofComplex (p * (z : ℂ))) +
      (∑ r ∈ Finset.range p, f (ofComplex (((z : ℂ) + r) / p))) = a * f z

/-- j 为酉归一化 theta 的乘子，负半权形式 g 取其共轭。
两个符号分别由归一化的 Atkin–Lehner 算子给出。 -/
theorem main :
    ∀ (M : ℕ) (b : ℤ), 0 < M → (M : ℤ) ∣ 1 + 4 * b →
    ∀ (D : Set ℍ), IsFundamentalDomain (level M) D volume →
    ∀ (f g : ℍ → ℂ) (j : Gamma1 4 → ℍ → ℂ) (ε η : ℝ),
    HeckeMaass (4 * M) f → Maass (-(1/2)) g →
    (∀ A z, ‖j A z‖ = 1) →
    (∀ (A : Gamma1 4) (z : ℍ), theta (A • z) = j A z * theta z) →
    (∀ (A : level M) (z : ℍ), g (A • z) = conj (j A.val z) * g z) →
    MemLp (fun z => f z * conj (theta z)) 2 (volume.restrict D) →
    MemLp g 2 (volume.restrict D) →
    ε ^ 2 = 1 → η ^ 2 = 1 → ε ≠ η →
    (∀ z, f (W b z) = ε * f z) →
    (∀ z, g (W b z) = η * conj (j (delta b) (fricke • z) * phase z) * g z) →
    (∫ z in D, f z * conj (theta z) * conj (g z)) = 0 := by sorry

end
end OMA.S_mo_469967_c2
