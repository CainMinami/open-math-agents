-- corrects: arxiv-2512.19421
import Mathlib

/-!
Hölder regularity for the local doubly nonlinear equation: separated solutions, and a limit on the exponent

Karthik Adimurthi, Mitesh Modasiya, "Hölder regularity of doubly nonlinear nonlocal quasilinear parabolic equations in
some mixed singular-degenerate regime", https://arxiv.org/abs/2512.19421

Question: the paper proves Hölder regularity for the nonlocal equation in a mixed range of (p, q) and says "the
analogous regularity in the local problem remains open", that is, for bounded weak solutions of
(|u|^(q-2) u)_t = div(|grad u|^(p-2) grad u), for instance when 2 < p < q or q < p < 2.

Partial answer, in one space dimension, for all p, q > 1, so in the mixed ranges too:
(1) every solution of the separated form u(x, t) = X(x) T(t) on an open set I times (0, ∞), of any sign, is
    Lipschitz in x and Hölder in t on compact sets, with time exponent 1 if q ≤ p + 1 and 1/(q - p) if q > p + 1;
(2) for q > p + 1 that exponent is the best possible one: there is a continuous nonnegative solution on
    (0, ∞) x (0, ∞) (explicit and separated in the proof), zero up to time 1, that is not Hölder in t at t = 1 with any exponent above 1/(q - p).
By (2), a Hölder theorem for the local problem cannot have a time exponent above 1/(q - p) when q > p + 1; that
includes part of the mixed range 2 < p < q.

Not covered: solutions that are not separated, and space dimension above one, so the question stays open.
Modelling: `IsSolution` asks the equation pointwise: u is differentiable in x, and |u|^(q-2) u has a t-derivative
equal to the x-derivative of the flux |u_x|^(p-2) u_x. Real powers, with |0|^a * 0 = 0.
The parent stated an elementary inequality for powers. We did not check whether (1), (2) are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2512_19421_c2

open Set

/-- The odd power `|v|^(q-2) v`. -/
noncomputable def pw (q v : ℝ) : ℝ := |v| ^ (q - 2) * v

/-- `u(x, t)` solves `(|u|^(q-2) u)_t = (|u_x|^(p-2) u_x)_x` on `I × (0, ∞)`. -/
def IsSolution (p q : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ t, 0 < t → DifferentiableAt ℝ (fun y => u y t) x ∧
    ∃ D, HasDerivAt (fun τ => pw q (u x τ)) D t ∧
      HasDerivAt (fun y => pw p (deriv (fun z => u z t) y)) D x

/-- The time exponent: `1` if `q ≤ p + 1`, and `1 / (q - p)` otherwise. -/
noncomputable def timeExp (p q : ℝ) : ℝ := if q ≤ p + 1 then 1 else 1 / (q - p)

theorem main : ∀ p q : ℝ, 1 < p → 1 < q →
    (∀ (I : Set ℝ) (X T : ℝ → ℝ), IsOpen I → IsSolution p q I (fun x t => X x * T t) →
      ∀ a b t₁ t₂, Icc a b ⊆ I → 0 < t₁ →
        ∃ C, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc t₁ t₂,
          |X x * T t - X y * T s| ≤ C * (|x - y| + |t - s| ^ timeExp p q)) ∧
    (p + 1 < q → ∃ u : ℝ → ℝ → ℝ, IsSolution p q (Ioi 0) u ∧
      (∀ x ∈ Ioi (0 : ℝ), ∀ t, 0 ≤ u x t) ∧ ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
      (∀ x ∈ Ioi (0 : ℝ), ∀ t ≤ 1, u x t = 0) ∧
      ∀ x ∈ Ioi (0 : ℝ), ∀ α, 1 / (q - p) < α → ∀ C δ, 0 < δ →
        ∃ t ∈ Ioo 1 (1 + δ), C * |t - 1| ^ α < |u x t - u x 1|) := by sorry

end OMA.S_arxiv_2512_19421_c2
