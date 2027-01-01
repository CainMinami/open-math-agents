-- corrects: mo-506155
import Mathlib

/-!
# Non-equivalent norms in the Picard–Lindelöf fixed-point argument
Source: https://mathoverflow.net/questions/506155, asked by LefevresL.
For the initial-value problem y' = f(t, y), y(t₀) = y₀, with f Lipschitz in y with constant L, the
Picard operator (T y)(t) = y₀ + ∫_{t₀}^t f(s, y(s)) ds is a contraction of C([t₀, t₀ + h]) for the
sup norm when h < 1/L, and for every h > 0 for the Bielecki norm sup e^{-α(t - t₀)} |y(t)| with
α > L; but the Bielecki norm is equivalent to the sup norm. The asker wants to know whether, beyond
such equivalent norms, there are strictly non-equivalent norms (or metric structures) on spaces of
continuous functions with which one can carry out the Banach fixed-point proof.

The earlier statement mo-506155 assumed that T already contracts for the sup norm and asked only
for some complete metric, which a trivial modification of the sup metric provides.

How `main` matches the question. `main` is a conjunction of three parts, for every interval
[t₀, t₀ + h] with h > 0 (h = 0 would be a single point) and every Lipschitz constant L ≥ 0.
Functions take values in any nontrivial real Banach space `E`; this covers the scalar case `E = ℝ`
of the question and `ℝⁿ`. `E = 0` is excluded only because `C(I, 0)` is the zero space, on which
all norms are equivalent.
* Part 1 answers the question: yes, with a norm. There are a norm `N` on `C([t₀, t₀ + h], E)` (the
  proof uses the weighted L¹ norm `∫_{t₀}^{t₀+h} e^{-a(t - t₀)} ‖y(t)‖ dt` with `a = L + 1`) which
  is NOT equivalent to the sup norm, and one constant `q < 1` (it is `L/(L + 1)`), such that for
  every continuous `f` which is `L`-Lipschitz in `y` and every `y₀`, the Picard operator of the
  question (`picard` below) maps `C([t₀, t₀ + h], E)` to itself and is a `q`-contraction for `N`,
  for every `h`. All conclusions of the Banach fixed-point theorem hold for it: `T` has exactly one
  fixed point `y`, and for every start `u` the Picard iterates `Tᵏ u` converge to `y` (uniformly,
  which is convergence in `C([t₀, t₀ + h], E)`, hence also for `N`) with Banach's error bound
  `N(Tᵏ u - y) ≤ qᵏ/(1 - q) · N(T u - u)`. Part 1 also records the price: `N` is not complete, so
  the last step of Banach's proof (a Cauchy sequence has a limit) is supplied by the smoothing of
  `T` and not by completeness of `N`; Part 3 shows that this price cannot be avoided. (A fixed
  point of `T` is the same as a solution of the initial-value problem on [t₀, t₀ + h] by the
  fundamental theorem of calculus; that step does not involve the norm and is not repeated in
  `main`.)
* Part 2 is the remark of Jochen Wengenroth on the question page: every complete norm on
  `C([t₀, t₀ + h], E)` for which the point evaluations are continuous is equivalent to the sup norm
  (closed graph theorem). So a non-equivalent norm as asked for cannot at the same time be complete
  and have continuous point evaluations; Part 1 shows what remains possible beyond this remark.
* Part 3 drops the assumption on point evaluations for the norms that matter here (complete norms
  without continuous point evaluations exist by a Hamel basis argument). If `L > 0`, every complete
  norm `N` on `C([t₀, t₀ + h], E)` for which every Picard operator `T` as in Part 1 (every
  continuous `f` that is `L`-Lipschitz in `y`, every `y₀`) is a contraction,
  `N(T u - T v) ≤ q · N(u - v)` with some `q < 1` that may depend on `f` and `y₀`, is equivalent to
  the sup norm. So under the strict reading, in which a Banach fixed-point proof needs a complete
  norm, the answer is no: every complete norm that works for all such `f` is equivalent to the sup
  norm, and a non-equivalent norm that works, such as the one of Part 1, is necessarily incomplete.
  (`L > 0` is needed: for `L = 0` every `T` is constant, so every norm qualifies. The requirement
  "for all such `f`" is the one of the question and of Part 1; for one fixed `f`, for example
  `f = 0`, every norm qualifies.)
Norms are functions with the three norm axioms (`IsNorm`); equivalence with the sup norm
(`EquivSup`) is the usual two-sided bound; completeness (`IsCompleteNorm`) means that every Cauchy
sequence for `N` converges for `N`.
Prior work: the Bielecki norm (A. Bielecki, Bull. Acad. Polon. Sci. 4 (1956), 261–264), as
described in the question; the comment of Jochen Wengenroth on the question page, which is Part 2;
Jarosław Kwapisz, Weighted norms and Volterra integral equations in L^p spaces, J. Appl. Math.
Stochastic Anal. 4 (1991), no. 2, 161–164, doi:10.1155/S1048953391000126
(https://eudml.org/doc/46646), who shows that with suitable weighted L^p norms nonlinear Volterra
integral operators, the Picard operator among them, are Banach contractions on a finite interval
of any length (he also cites an earlier attempt by Beesack for p = 2). The weighted L¹
contraction of Part 1 is the p = 1 case of Kwapisz's weighted L^p method, restricted to continuous
functions; the question page has no answer applying it to this question. The proof of Part 3
uses the separating-space (gliding hump) method of automatic continuity theory (A. M. Sinclair,
Automatic continuity of linear operators, LMS Lecture Note Ser. 21, Cambridge Univ. Press, 1976;
H. G. Dales, Banach algebras and automatic continuity, Oxford Univ. Press, 2000).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_506155_c2

open Set Filter Topology

universe u

/-- `N` is a norm on the real vector space `V`: subadditive, absolutely homogeneous and definite
(nonnegativity follows from these). -/
def IsNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) : Prop :=
  (∀ u v, N (u + v) ≤ N u + N v) ∧ (∀ (c : ℝ) u, N (c • u) = |c| * N u) ∧ ∀ u, N u = 0 → u = 0

/-- `N` is complete: every Cauchy sequence for `N` converges for `N`. -/
def IsCompleteNorm {V : Type*} [AddCommGroup V] (N : V → ℝ) : Prop :=
  ∀ s : ℕ → V, (∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, N (s m - s n) < ε) →
    ∃ v, Tendsto (fun n => N (s n - v)) atTop (𝓝 0)

/-- `N` is equivalent to the uniform (sup) norm `‖·‖` of `C(K, E)`. -/
def EquivSup {K E : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E]
    (N : C(K, E) → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u, c * ‖u‖ ≤ N u ∧ N u ≤ C * ‖u‖

/-- The Picard operator of the question, `(T y)(t) = y₀ + ∫_{t₀}^t f(s, y(s)) ds` for `t` in
`[t₀, t₀ + h]`. The projection `projIcc` of `ℝ` onto the interval only serves to write `f` and `y`
as functions on `ℝ` inside the integral; for `s` between `t₀` and `t` it does nothing. -/
noncomputable def picard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ h : ℝ}
    (hh : 0 ≤ h) (f : Icc t₀ (t₀ + h) → E → E) (y₀ : E) (y : C(Icc t₀ (t₀ + h), E))
    (t : Icc t₀ (t₀ + h)) : E :=
  y₀ + ∫ s in t₀..(t : ℝ), f (projIcc t₀ (t₀ + h) (le_add_of_nonneg_right hh) s)
    (y (projIcc t₀ (t₀ + h) (le_add_of_nonneg_right hh) s))

/-- Part 1: for every interval `[t₀, t₀ + h]` (`h > 0`) and Lipschitz constant `L ≥ 0` there are a
norm `N` on `C([t₀, t₀ + h], E)` which is not equivalent to the sup norm (and not complete), and a
`q < 1`, such that for every continuous `f` that is `L`-Lipschitz in `y` and every `y₀` the Picard
operator `T` maps continuous functions to continuous functions, is a `q`-contraction for `N`, has
exactly one fixed point `y`, and its iterates from any start `u` converge to `y` uniformly and
satisfy Banach's error bound for `N`.
Part 2 (Wengenroth): every complete norm on `C([t₀, t₀ + h], E)` with continuous point evaluations
is equivalent to the sup norm.
Part 3: if `L > 0`, every complete norm on `C([t₀, t₀ + h], E)` for which every such Picard operator
is a contraction is equivalent to the sup norm. -/
theorem main : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] (t₀ h L : ℝ) (hh : 0 < h), 0 ≤ L →
    (∃ (N : C(Icc t₀ (t₀ + h), E) → ℝ) (q : ℝ), IsNorm N ∧ ¬ EquivSup N ∧ ¬ IsCompleteNorm N ∧
      0 ≤ q ∧ q < 1 ∧
      ∀ (f : Icc t₀ (t₀ + h) → E → E) (y₀ : E), Continuous (Function.uncurry f) →
        (∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖) →
        ∃ T : C(Icc t₀ (t₀ + h), E) → C(Icc t₀ (t₀ + h), E),
          (∀ u, ⇑(T u) = picard hh.le f y₀ u) ∧
          (∀ u v, N (T u - T v) ≤ q * N (u - v)) ∧
          ∃ y, T y = y ∧ (∀ z, T z = z → z = y) ∧
            ∀ u, Tendsto (fun k => T^[k] u) atTop (𝓝 y) ∧
              ∀ k : ℕ, N (T^[k] u - y) ≤ q ^ k / (1 - q) * N (T u - u)) ∧
    (∀ N : C(Icc t₀ (t₀ + h), E) → ℝ, IsNorm N → IsCompleteNorm N →
      (∀ t, ∃ C, ∀ u, ‖u t‖ ≤ C * N u) → EquivSup N) ∧
    (0 < L → ∀ N : C(Icc t₀ (t₀ + h), E) → ℝ, IsNorm N → IsCompleteNorm N →
      (∀ (f : Icc t₀ (t₀ + h) → E → E) (y₀ : E), Continuous (Function.uncurry f) →
        (∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖) →
        ∃ T : C(Icc t₀ (t₀ + h), E) → C(Icc t₀ (t₀ + h), E),
          (∀ u, ⇑(T u) = picard hh.le f y₀ u) ∧ ∃ q < 1, ∀ u v, N (T u - T v) ≤ q * N (u - v)) →
      EquivSup N) := by
  sorry

end OMA.S_mo_506155_c2
