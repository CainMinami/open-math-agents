-- corrects: mo-219412
import Mathlib

/-!
elliptic regularity of Neumann problem on Square, https://mathoverflow.net/questions/219412
Credit: @pankajarm
Defect of the parent: its test functions are `ContDiff ℝ ⊤`, i.e. real analytic, so the only compactly supported one is
zero and its "weak gradient" is unrelated to `u`; it also asserts regularity for coefficients that are smooth only in
the open square. Here test functions are `C^1`, so weak gradients are genuine, and the problem is
`-Δu + a(x) u_x + b(y) u_y + u = f` on the open unit square with zero Neumann data, in the variational form.
`main` shows that the question read literally ("`a(x), b(y)` are smooth in `Ω`") has a negative answer: there are `a, b`
smooth in the open interval, `f` Holder of every exponent `0 < α ≤ 1` on the square, and a variational solution `u` in
`H^1` such that no function equal to `u` almost everywhere is `C^2` on the closed square. The example is
`u = (2/3) x^(3/2) - (2/5) x^(5/2)`, `b = 0`, `f = u`, with `a` unbounded at the edges `x = 0` and `x = 1`.
This is a partial answer: it shows that smoothness of `a, b` up to the boundary must be assumed. The case of such
coefficients, which the asker most likely intends and for which an answer cites Grisvard, Theorem 6.4.2.6, is not covered.
-/

open Set MeasureTheory
open scoped NNReal

namespace OMA.S_mo_219412_c2

def square : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

def closedSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

noncomputable def dx (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x : ℝ => φ (x, p.2)) p.1

noncomputable def dy (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y : ℝ => φ (p.1, y)) p.2

/-- `u` is in `H^1` of the open square, with weak first derivatives `ux` and `uy`. -/
def WeakGradient (u ux uy : ℝ × ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict square) ∧ MemLp ux 2 (volume.restrict square) ∧
  MemLp uy 2 (volume.restrict square) ∧
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ square →
    (∫ p in square, u p * dx φ p + ux p * φ p) = 0 ∧
    (∫ p in square, u p * dy φ p + uy p * φ p) = 0

/-- Variational solution with zero Neumann data: the test functions are not restricted on the boundary. -/
def NeumannSolution (a b : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) : Prop :=
  ∃ ux uy : ℝ × ℝ → ℝ, WeakGradient u ux uy ∧
    IntegrableOn (fun p => a p.1 * ux p + b p.2 * uy p) square ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ →
      (∫ p in square, ux p * dx φ p + uy p * dy φ p +
        (a p.1 * ux p + b p.2 * uy p + u p - f p) * φ p) = 0

theorem main : ∃ (a b : ℝ → ℝ) (f u : ℝ × ℝ → ℝ),
    (∀ n : ℕ, ContDiffOn ℝ n a (Ioo 0 1)) ∧ (∀ n : ℕ, ContDiffOn ℝ n b (Ioo 0 1)) ∧
    (∀ α : ℝ≥0, 0 < α → α ≤ 1 → ∃ K : ℝ≥0, HolderOnWith K α f square) ∧
    NeumannSolution a b f u ∧
    ∀ v : ℝ × ℝ → ℝ, v =ᵐ[volume.restrict square] u → ¬ ContDiffOn ℝ 2 v closedSquare := by sorry

end OMA.S_mo_219412_c2
