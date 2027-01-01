-- corrects: mse-2577336
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.PNat.Basic

/-!
# Evaluating ₄F₃(1,1,1,3; 3/2,5/2,5/2; 1)

Source https://math.stackexchange.com/questions/2577336
Original formalization by sachmeetsb. The original proof by xor2k establishes
the reduction to elliptic integrals included in the question.

This edition addresses the question in the author's stated sense of a
formula in known numerical constants. The two additional constants have
independent origins. They are defined here by their classical series.

* The expected exit time for standard planar Brownian motion from the centre
  of the square of circumradius one uses the hyperbolic series in Coffey,
  https://arxiv.org/abs/1203.5142, (3.9)–(3.10).
* The spanning-tree constant per vertex of the body-centred cubic lattice
  is 64/π³ times L(η(4τ)⁶,3), as in Guttmann and Rogers,
  https://arxiv.org/abs/1207.2815, §5.2. Squaring the Jacobi expansion
  η(4τ)³ = ∑ χ(j) j Q^(j²/2), j ≥ 1, gives the lattice sum below with
  factor 512/π³. The extra j = 0 summand is zero.

The theorem proves summability of both defining series and the exact
hypergeometric sum. The last equality simplifies the author's expression
for the volume in the nonnegative orthant. The geometric interpretation
of that expression and the probabilistic interpretations of the constants
are outside the formal claim.
-/

namespace OMA.S_mse_2577336_c2

open scoped Real

/- Adapted from sachmeetsb, https://github.com/lefttosolve2/open-math-agents/blob/a62d16b95ad36672cdba39291e0a41b68196191e/statements/mse-2577336.lean#L50-L55 -/

/-- Rising factorial and the individual terms of the series in the question. -/
noncomputable def poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

noncomputable def term (n : ℕ) := poch 1 n * poch 1 n * poch 1 n * poch 3 n /
    (poch (3 / 2) n * poch (5 / 2) n * poch (5 / 2) n * (n.factorial : ℝ))

/-- The real character modulo four, with values 0, 1, 0, -1. -/
noncomputable def chi (n : ℕ) : ℝ := (Complex.I^n).im

/-- The sech series for mean exit from the square inscribed in the unit disk. -/
noncomputable def exitTerm (b : ℕ+) :=
  chi b.val / ((b.val:ℝ)^3 * Real.cosh (π*b.val/2))
noncomputable def squareExit := 1/2 - 16/π^3 * ∑' b, exitTerm b

noncomputable def kernel (u v : ℝ) := u * v / (u^2 + v^2)^3

/-- Gaussian lattice series for the body-centred cubic spanning-tree constant. -/
noncomputable def treeTerm (p : ℕ+ × ℕ) :=
  chi p.1.val * (chi p.2 * kernel p.2 p.1.val)

noncomputable def bcc := 512/π^3 * ∑' p, treeTerm p

noncomputable def ratio := π / Real.Gamma (3/4)^4
noncomputable def wholeVolume :=
  (π^4 + 12*Real.Gamma (3/4)^8)/(24*Real.Gamma (3/4)^4)

noncomputable def value :=
  27/16 * (wholeVolume * (1 - 2*squareExit) + 2*bcc/ratio - 8/3)

theorem main :
    Summable exitTerm ∧ Summable treeTerm ∧ HasSum term value ∧
      wholeVolume/16 + (∑' n, term n)/27 =
        (wholeVolume * (1-squareExit) + bcc/ratio)/8 - 1/6 := by
  sorry

end OMA.S_mse_2577336_c2
