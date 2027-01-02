-- corrects: mo-190890
import Mathlib

/-!
MathOverflow 190890 的有序素数双乘积。右端仅使用 ζ 的连续对数、
Möbius 函数与初等运算。以实点 2 处的主值固定对数分支。
-/

namespace OMA.S_mo_190890_c2

open Complex ArithmeticFunction

def ZetaLog (L : ℂ → ℂ) : Prop :=
  ContinuousOn L {z | 1 < z.re} ∧ L 2 = log (riemannZeta 2) ∧
    ∀ z : ℂ, 1 < z.re → exp (L z) = riemannZeta z

noncomputable def term (L : ℂ → ℂ) (z : ℂ) (m : ℕ+) : ℂ :=
  (moebius m : ℂ) / (m : ℕ) * L ((m : ℕ) * z)

noncomputable def coeff (L : ℂ → ℂ) (s : ℂ) (k : ℕ+) : ℂ :=
  (∑' m, term L ((k : ℕ) * s) m) ^ 2 / (k : ℕ)

theorem main : (∃ L, ZetaLog L) ∧ ∀ L, ZetaLog L → ∀ s : ℂ, 1 < s.re →
    (∀ k : ℕ+, Summable (term L ((k : ℕ) * s))) ∧
    Summable (coeff L s) ∧
    HasProd (fun pq : Nat.Primes × Nat.Primes =>
      (1 - ((pq.1 : ℂ) * (pq.2 : ℂ)) ^ (-s))⁻¹)
      (exp (∑' k, coeff L s k)) := by sorry

end OMA.S_mo_190890_c2
