-- corrects: arxiv-2112.04275
import Mathlib

/-!
Alternating N-expansions, https://arxiv.org/abs/2112.04275 (K. Dajani, N. Langeveld)

Conjecture 1 of the paper: for a simple system on more than two intervals, with
T_T(x, y) = (T(x), N / (d_1(x) + y)) and X = ⋂_i T_T^i(Ω × [0, ∞)), the map T_T is a.e. bijective on X and
the measure with density N / (N + x y)² (normalised) makes (T_T, X) the natural extension of T.

Background result: the density part. On the cylinder where the first digit is d, T_T is the map
S_d(x, y) = (N / x - d, N / (d + y)), and `main` says that S_d preserves the measure with density
N / (N + x y)²: for every measurable A ⊆ {(x, y) : x > 0, d + y > 0},
∫ over S_d(A) of the density equals ∫ over A of the density (Lebesgue measure on ℝ²; a divergent integral
is 0 by Lean's convention).
Not covered: that X has positive measure (the gap in the paper's partial proof), that T_T is a.e. bijective
on X, and that (T_T, X) is the natural extension of T; so the conjecture is not settled here. This invariance is a standard computation for
N-continued fraction maps, used in the paper's partial proof.
What was wrong with the parent: it computed integrals for the solved two-interval case only.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2112_04275_c2

/-- The planar density `N / (N + x y)²`. -/
noncomputable def density (N : ℕ) (p : ℝ × ℝ) : ℝ := (N : ℝ) / ((N : ℝ) + p.1 * p.2) ^ 2

/-- The natural-extension map on the cylinder with first digit `d`. -/
noncomputable def branch (N d : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := ((N : ℝ) / p.1 - d, (N : ℝ) / (d + p.2))

theorem main : ∀ N d : ℕ, 0 < N → ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    A ⊆ {p | 0 < p.1 ∧ 0 < (d : ℝ) + p.2} →
    ∫ p in branch N d '' A, density N p = ∫ p in A, density N p := by
  sorry

end OMA.S_arxiv_2112_04275_c2
