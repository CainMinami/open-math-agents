-- corrects: oeis-a010786
import Mathlib

/-!
OEIS A010786，Vaclav Kotesovec（2018-10-03）的猜想。
按通常的渐近等价理解原式，常数 A085361 用其 ζ 级数定义。
https://oeis.org/A010786
https://oeis.org/A085361
-/

namespace OMA.S_oeis_a010786_c2

open Real Filter Asymptotics

def a (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, n / k

noncomputable def A085361 : ℝ :=
  ∑' m : ℕ, ((riemannZeta ((m : ℂ) + 2)).re - 1) / ((m : ℝ) + 1)

theorem main :
    (fun n : ℕ => Real.log (a n : ℝ)) ~[atTop]
      (fun n : ℕ => A085361 * ((n : ℝ) - Real.log (2 * π * n) / 2)) := by sorry

end OMA.S_oeis_a010786_c2
