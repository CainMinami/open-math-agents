-- corrects: arxiv-2010.02981
import Mathlib

/-!
The periodic Lieb-Thirring inequality: periodic optimizers at the exponent 3/2 in dimension one,
https://arxiv.org/abs/2010.02981
Credit: @Harry-Jing

Source: R. L. Frank, D. Gontier, M. Lewin, The periodic Lieb-Thirring inequality. The paper conjectures
(Conjecture 1.2) that the best Lieb-Thirring constant L(gamma, d) is always attained either by a potential
with finitely many bound states or by a periodic potential in the periodic inequality
  (1.5)  Tr_vol (-Delta + V)_-^gamma  <=  L(gamma, d) * (mean of V_-^(gamma + d/2) over a period).
That conjecture is open in general. The case that the paper itself settles is its Theorem 2.1, which is what
this edition states: for gamma = 3/2 and d = 1, where L(3/2, 1) = 3/16, every Lame potential
  V_k(x) = 2 k^2 sn(x|k)^2 - 1 - k^2,   0 < k < 1,
which has minimal period 2 K(k), gives equality in the periodic inequality.

Kind: a partial answer (Theorem 2.1 of the paper, by Frank, Gontier and Lewin), not the conjecture.
NOT covered: the conjecture for other exponents and dimensions, and the inequality itself. That 3/16 is the best
constant L(3/2, 1), for finite systems and for periodic ones, is the theorem of Lieb and Thirring (1976), which the
paper quotes; here the number 3/16 appears and its optimality is not proved.

The earlier statement was only equation (1.7), the evaluation of the semiclassical phase-space integral by
Gamma functions; it said nothing about a Schrodinger operator, the inequality or a periodic optimizer.

Conventions. K and sn are defined from the incomplete elliptic integral of the first kind with modulus k (not
parameter k^2): sn(x|k) = sin(am(x|k)), am the inverse of the integral. The trace per unit volume is the paper's
formula (1.4), (2 pi)^(-1) * (integral over the Brillouin zone (-pi/l, pi/l]) of the sum over n of (eps_n(xi))_-^gamma.
The sum over n, eigenvalues counted with multiplicity, is written as the sum over all E < 0 of the dimension of the
space of Bloch waves of energy E and quasimomentum xi times |E|^gamma. Bloch waves are classical (twice continuously
differentiable) solutions, which is the right notion for continuous potentials such as V_k; u is a Bloch wave exactly when
exp(-i xi x) u(x) is a periodic eigenfunction of (-i d/dx + xi)^2 + V. The dimension is at most 2
(a linear second order equation), so finrank is the true dimension. The trace takes values in [0, infinity].
-/

namespace OMA.S_arxiv_2010_02981_c2

open MeasureTheory
open scoped ENNReal

/-- The incomplete elliptic integral of the first kind with modulus `k`:
the integral of `1 / sqrt (1 - k^2 sin^2 t)` for `t` from `0` to `φ`. -/
noncomputable def ellipticF (k φ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..φ, 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)

/-- The complete elliptic integral of the first kind `K(k)` with modulus `k`. -/
noncomputable def ellipticK (k : ℝ) : ℝ := ellipticF k (Real.pi / 2)

/-- The Jacobi amplitude `am(x|k)`: the inverse function of the incomplete elliptic integral
(a bijection of the real line when `0 < k < 1`). -/
noncomputable def jacobiAm (k : ℝ) : ℝ → ℝ := Function.invFun (ellipticF k)

/-- The Jacobi elliptic function `sn(x|k)` with modulus `k`. -/
noncomputable def jacobiSn (k x : ℝ) : ℝ := Real.sin (jacobiAm k x)

/-- The periodic Lame potential `V_k(x) = 2 k^2 sn(x|k)^2 - 1 - k^2`. -/
noncomputable def lamePotential (k x : ℝ) : ℝ := 2 * k ^ 2 * jacobiSn k x ^ 2 - 1 - k ^ 2

/-- The space of Bloch waves of energy `E` and quasimomentum `ξ` of the Schrodinger operator
`-d^2/dx^2 + V` with an `l`-periodic continuous potential `V`: the twice continuously differentiable
complex functions `u` with `-u'' + V u = E u` and `u (x + l) = exp (i ξ l) u x`. -/
def blochSpace (V : ℝ → ℝ) (l ξ E : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | ContDiff ℝ 2 u ∧
    (∀ x, -deriv (deriv u) x + (V x : ℂ) * u x = (E : ℂ) * u x) ∧
    ∀ x, u (x + l) = Complex.exp (Complex.I * (ξ * l : ℝ)) * u x}
  zero_mem' := by
    refine ⟨contDiff_const, fun x => ?_, fun x => by simp⟩
    have h : deriv (0 : ℝ → ℂ) = 0 := by funext y; simp
    simp [h]
  add_mem' := by
    rintro u v ⟨hu, hu1, hu2⟩ ⟨hv, hv1, hv2⟩
    refine ⟨hu.add hv, fun x => ?_, fun x => ?_⟩
    · have du : Differentiable ℝ u := hu.differentiable (by norm_num)
      have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
      have du' : Differentiable ℝ (deriv u) :=
        (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) u by simpa [one_add_one_eq_two] using hu)).2.2.differentiable
          (by norm_num)
      have dv' : Differentiable ℝ (deriv v) :=
        (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) v by simpa [one_add_one_eq_two] using hv)).2.2.differentiable
          (by norm_num)
      have h : deriv (u + v) = deriv u + deriv v := by
        funext y; exact deriv_add (du y) (dv y)
      rw [h, deriv_add (du' x) (dv' x), Pi.add_apply]
      linear_combination hu1 x + hv1 x
    · rw [Pi.add_apply, Pi.add_apply, hu2, hv2]; ring
  smul_mem' := by
    rintro a u ⟨hu, hu1, hu2⟩
    refine ⟨contDiff_const.smul hu, fun x => ?_, fun x => ?_⟩
    · have h : deriv (a • u) = a • deriv u := by
        funext y; exact deriv_const_smul_field a u
      rw [h, show deriv (a • deriv u) x = a • deriv (deriv u) x from deriv_const_smul_field a _,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination a * hu1 x
    · rw [Pi.smul_apply, Pi.smul_apply, hu2, smul_eq_mul, smul_eq_mul]; ring

/-- The trace per unit volume of `(-d^2/dx^2 + V)_-^γ` for an `l`-periodic continuous potential `V`:
`(2 pi)^(-1)` times the integral over the Brillouin zone of the sum of `|E|^γ` over the negative
eigenvalues `E` of the Bloch fibre at quasimomentum `ξ`, counted with multiplicity. -/
noncomputable def traceVol (γ l : ℝ) (V : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ *
    ∫⁻ ξ in Set.Ioc (-(Real.pi / l)) (Real.pi / l),
      ∑' E : Set.Iio (0 : ℝ),
        (Module.finrank ℂ (blochSpace V l ξ (E : ℝ)) : ℝ≥0∞) * ENNReal.ofReal (|(E : ℝ)| ^ γ)

/-- The mean over a period of `V_-^(γ + 1/2)`, where `a_- = max 0 (-a)`: the right-hand side of the
one-dimensional periodic Lieb-Thirring inequality without its constant. -/
noncomputable def meanNegPart (γ l : ℝ) (V : ℝ → ℝ) : ℝ :=
  l⁻¹ * ∫ x in (0 : ℝ)..l, (max 0 (-V x)) ^ (γ + 1 / 2)

/-- Theorem 2.1 of Frank, Gontier and Lewin: for every modulus `0 < k < 1` the Lame potential `V_k` is
periodic with minimal period `2 K(k) > 0`, and it gives equality, with the constant
`L(3/2, 1) = 3/16`, in the periodic Lieb-Thirring inequality for `γ = 3/2`, `d = 1`. -/
theorem main : ∀ k : ℝ, 0 < k → k < 1 →
    0 < 2 * ellipticK k ∧
    Function.Periodic (lamePotential k) (2 * ellipticK k) ∧
    (∀ p : ℝ, 0 < p → Function.Periodic (lamePotential k) p → 2 * ellipticK k ≤ p) ∧
    traceVol (3 / 2) (2 * ellipticK k) (lamePotential k) =
      ENNReal.ofReal (3 / 16 * meanNegPart (3 / 2) (2 * ellipticK k) (lamePotential k)) := by sorry

end OMA.S_arxiv_2010_02981_c2
