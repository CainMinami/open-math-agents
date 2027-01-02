-- corrects: mo-232308
import Mathlib

/-!
MathOverflow 232308 (https://mathoverflow.net/questions/232308).
对任意奇素数和任意三个系数，给出原题 Legendre 字符和的整数求值公式。
只需提取多项式中次数为 p − 1 的倍数的系数（包括常数项）。
两个最小非负剩余分别计数正项和负项。
-/

namespace OMA.S_mo_232308_c2

open Polynomial

def moment {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) : ZMod p :=
  ∑ i ∈ Finset.range (P.natDegree + 1), if p - 1 ∣ i then -P.coeff i else 0

theorem main : ∀ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b c : ZMod p),
    (∑ u : (ZMod p)ˣ, quadraticChar (ZMod p) (u : ZMod p) *
      quadraticChar (ZMod p) ((u : ZMod p) - 4) *
      quadraticChar (ZMod p) (a * (u : ZMod p)^2 + b * (u : ZMod p) + c)) =
    let Q : Polynomial (ZMod p) :=
      (X * (X - 4) * (C a * X^2 + C b * X + C c)) ^ (p / 2)
    (((moment (Q^2) + moment Q) / 2).val : ℤ) -
      (((moment (Q^2) - moment Q) / 2).val : ℤ) := by sorry

end OMA.S_mo_232308_c2
