-- corrects: arxiv-1809.01279
import Mathlib

/-!
# The Wronskian form of bosonic reproduction forces the Bethe ansatz condition at each root

Source: https://arxiv.org/abs/1809.01279
Credit: @pankajarm; the source is by Chenliang Huang, Evgeny Mukhin, Benoit Vicedo and Charles Young.

In the source, a solution of the gl(M|N) Gaudin Bethe ansatz equations is encoded by polynomials,
and at an even simple root the bosonic reproduction step replaces y by y' with a Wronskian
equation Wr(y, y') = T. Background result for that step, over the complex numbers: if
y * ỹ' - y' * ỹ = T for polynomials y, ỹ, T, then at every root t of y with T(t) ≠ 0 the root is
simple (y'(t) ≠ 0) and T(t) y''(t) = T'(t) y'(t). When y has simple roots this is the Bethe
equation for the even root (y''/y' = T'/T at t), although that rewriting is not stated here.
The bijection conjecture for singular eigenvectors is not covered.
-/

namespace OMA.S_arxiv_1809_01279_c2

open Polynomial

theorem main :
    ∀ (y z T : ℂ[X]) (t : ℂ),
      y * derivative z - derivative y * z = T → y.eval t = 0 → T.eval t ≠ 0 →
      (derivative y).eval t ≠ 0 ∧
      T.eval t * (derivative (derivative y)).eval t =
        (derivative T).eval t * (derivative y).eval t := by
  sorry

end OMA.S_arxiv_1809_01279_c2
