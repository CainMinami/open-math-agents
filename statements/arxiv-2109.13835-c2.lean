-- corrects: arxiv-2109.13835
import Mathlib

/-!
Geodesics in Jet Space, https://arxiv.org/abs/2109.13835 (Alejandro Bravo-Doddoli, Richard Montgomery)

Conjecture of the paper: J^k is equi-optimal, that is, the cut time of every geodesic γ of the jet space J^k is independent
of the point of γ from which one starts.

Partial answer: `main` proves (1) the conjecture for k = 1, for all geodesics of J^1, in the stronger form that the set of
all T for which γ is minimizing on [s, s + T] does not depend on s; and (2) for every k, the conjecture for the geodesics of
constant polynomials (the horizontal lifts of lines), whose cut time is infinite from every starting point.
Non-constant polynomials for k ≥ 2 are not covered. Both cases are known: the paper says that the conjecture "is well-known
to hold for J^1, the Heisenberg group", and that lifts of lines are globally minimizing.

Model: J^k has coordinates x, u_0, ..., u_k. A C¹ curve is horizontal if u_j' = u_(j+1) x' for j < k, and its length is
∫ √(x'² + u_k'²). Following the paper, the geodesics parametrised by arc length come from polynomials F of degree at most k:
x'' = -F(x) F'(x), x'² + F(x)² = 1, u_k' = F(x). Minimality is among C¹ horizontal curves on the same parameter interval with
the same endpoints. The cut time from γ(s) is the supremum of the T ≥ 0 such that γ is minimizing on [s, s + T].

The parent stated only a lemma on limits of rescaled isometric lines in metric spaces, with no cut times in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2109_13835_c2

/-- A curve in jet space: `x` and the fibre coordinates `u j` (only `j ≤ k` matter in `J^k`). -/
structure Curve where
  x : ℝ → ℝ
  u : ℕ → ℝ → ℝ

/-- `c` is a `C¹` horizontal curve of `J^k`. -/
def Horizontal (k : ℕ) (c : Curve) : Prop :=
  ContDiff ℝ 1 c.x ∧ (∀ j ≤ k, ContDiff ℝ 1 (c.u j)) ∧
    ∀ j < k, ∀ t, deriv (c.u j) t = c.u (j + 1) t * deriv c.x t

noncomputable def length (k : ℕ) (c : Curve) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (deriv c.x t ^ 2 + deriv (c.u k) t ^ 2)

/-- The arc-length geodesic of `J^k` attached to the polynomial `F`. -/
def IsGeodesicOf (k : ℕ) (F : Polynomial ℝ) (γ : Curve) : Prop :=
  F.natDegree ≤ k ∧ Horizontal k γ ∧ ContDiff ℝ 2 γ.x ∧
    (∀ t, deriv (deriv γ.x) t = -(F.eval (γ.x t) * F.derivative.eval (γ.x t))) ∧
    (∀ t, deriv γ.x t ^ 2 + F.eval (γ.x t) ^ 2 = 1) ∧ ∀ t, deriv (γ.u k) t = F.eval (γ.x t)

/-- `γ` is minimizing between the parameters `a` and `b`. -/
def Minimizing (k : ℕ) (γ : Curve) (a b : ℝ) : Prop :=
  ∀ c : Curve, Horizontal k c → c.x a = γ.x a → c.x b = γ.x b →
    (∀ j ≤ k, c.u j a = γ.u j a ∧ c.u j b = γ.u j b) → length k γ a b ≤ length k c a b

noncomputable def cutTime (k : ℕ) (γ : Curve) (s : ℝ) : EReal :=
  ⨆ (T : ℝ) (_ : 0 ≤ T ∧ Minimizing k γ s (s + T)), (T : EReal)

theorem main :
    (∀ (F : Polynomial ℝ) (γ : Curve), IsGeodesicOf 1 F γ → ∀ s s' : ℝ,
      (∀ T ≥ 0, Minimizing 1 γ s (s + T) ↔ Minimizing 1 γ s' (s' + T)) ∧
      cutTime 1 γ s = cutTime 1 γ s') ∧
    ∀ (k : ℕ) (a : ℝ) (γ : Curve), IsGeodesicOf k (Polynomial.C a) γ → ∀ s : ℝ,
      cutTime k γ s = ⊤ := by sorry

end OMA.S_arxiv_2109_13835_c2
