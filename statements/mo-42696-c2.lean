-- corrects: mo-42696
import Mathlib

/-!
MathOverflow 42696（https://mathoverflow.net/questions/42696）。
采用 Espinosa 与 Moll 的 A generalized polygamma function（式 2.1）。
把两条倍乘式合并为整函数恒等式。在正整数阶，原式的 Gamma 因子有极点，
用括号内表达式对阶数的一阶导数恢复通常的 Hurwitz zeta 和负阶 Bernoulli 公式。
-/

namespace OMA.S_mo_42696_c2

open Complex Filter Topology HurwitzZeta

/-- 以 Dirichlet 级数及其解析延拓刻画复参数 q 的 Hurwitz zeta。 -/
def IsHurwitz (q : ℂ) (Z : ℂ → ℂ) : Prop :=
  (∀ n : ℕ, (n : ℂ) + q ≠ 0) ∧
  (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ Z s) ∧
  Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 1) ∧
  ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ 1 / (n + q : ℂ) ^ s) (Z s)

/-- 在 s = 1 处按留数补值。 -/
noncomputable def regular (Z : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * Z s

/-- 广义 Bernoulli 函数 B_z(q) = -z ζ(1-z,q)，其中 B₀(q) = 1。 -/
noncomputable def bern (Z : ℂ → ℂ) (z : ℂ) : ℂ := regular Z (1 - z)

/-- ζ(s,q) / Γ(1-s) 的整延拓，利用 Gamma 递推式消去 s = 1 处的奇点。 -/
noncomputable def normalized (Z : ℂ → ℂ) (s : ℂ) : ℂ :=
  -regular Z s * (Gamma (1 - s + 1))⁻¹

/-- 平衡 polygamma，等价于对 exp(γw) ζ(w+1,q) / Γ(-w) 求导再乘 exp(-γw)。 -/
noncomputable def psi (Z : ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (normalized Z) (w + 1) + Real.eulerMascheroniConstant * normalized Z (w + 1)

/-- 原题第一式的括号，Z、A、C 分别对应 q、q/2、(q+1)/2。 -/
noncomputable def difference (Z A C : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (-s) * (psi C (s - 1) + psi A (s - 1)) - psi Z (s - 1)

/-- 两式的统一化简、在 Gamma 正则处的反解及正整数阶的去奇点公式。 -/
def Connections (Z A C : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, difference Z A C s = log 2 * normalized Z s) ∧
  (∀ s : ℂ, Gamma (1 - s) ≠ 0 →
    Z s = Gamma (1 - s) * difference Z A C s / log 2) ∧
  (∀ z : ℂ, Gamma (z + 1) ≠ 0 →
    bern Z z = -Gamma (z + 1) * difference Z A C (1 - z) / log 2) ∧
  (∀ z : ℂ, Gamma (z + 1) ≠ 0 →
    psi Z (-z) = (deriv (bern Z) z -
      (Real.eulerMascheroniConstant + digamma (z + 1)) * bern Z z) / Gamma (z + 1)) ∧
  ∀ n : ℕ, 0 < n →
    difference Z A C (n + 1) = 0 ∧
    deriv (difference Z A C) (n + 1) / log 2 = psi Z n ∧
    psi Z n = (-1 : ℂ) ^ (n + 1) * n.factorial * Z (n + 1) ∧
    psi Z n = (-1 : ℂ) ^ (n + 1) * n.factorial * (bern Z (-n) / n)

/-- 复参数的通式，以及 Mathlib 的 Hurwitz zeta 在基本区间上的无条件实例。
同时把正整数阶 k+1（k ≥ 1）与通常的 Bernoulli 多项式联系起来。 -/
theorem main :
    (∀ (q : ℂ) (Z A C : ℂ → ℂ), IsHurwitz q Z → IsHurwitz (q / 2) A →
      IsHurwitz ((q + 1) / 2) C → Connections Z A C) ∧
    (∀ q : ℝ, q ∈ Set.Ioc (0 : ℝ) 1 →
      Connections (hurwitzZeta q) (hurwitzZeta (↑(q / 2 : ℝ) : UnitAddCircle))
        (hurwitzZeta (↑((q + 1) / 2 : ℝ) : UnitAddCircle)) ∧
      ∀ k : ℕ, k ≠ 0 → bern (hurwitzZeta q) (k + 1) =
        ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℂ)).eval (q : ℂ)) := by sorry

end OMA.S_mo_42696_c2
