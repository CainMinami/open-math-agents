-- corrects: arxiv-2511.16173
import Mathlib

/-!
Gibbs polystability of Fano manifolds, stability thresholds and symmetry breaking,
https://arxiv.org/abs/2511.16173 (R. Andreasson, R. J. Berman, L. Svensson)

Question (Conjecture 1.1). "Let (X, Δ) be a log Fano manifold. Then (X, Δ) is Gibbs polystable iff it
is uniformly Gibbs polystable iff (X, Δ) is K-polystable." Gibbs polystability asks that the
thresholds γ^(N)(X) = lct(X^N; D^(N)) have lim inf ≥ 1 and that γ_PS^(N)(X), the same log canonical
threshold on the GIT semistable locus of X^N, is > 1 for large N; uniform means lim inf γ_PS^(N) > 1.

Background result: the thresholds of the Kähler-Einstein curve X = P¹, Δ = 0. This case is known: it is
part of Theorem 1.3 of the paper (Propositions 2.8 and 2.9), proved there with the Fulton-MacPherson
compactification; the proof here is an elementary one. `main` states, for N ≥ 2 points:
(1) at a configuration x whose largest multiplicity (number of equal points) is m ≥ 2, the local
threshold is (N-1)/m; (2) on the whole space it is 1 - 1/N; (3) for N ≥ 4, on the semistable locus it is
(N-1)/⌊N/2⌋, which is ≥ 2(1 - 1/N) > 1. So P¹ is uniformly Gibbs polystable, as the conjecture predicts.
Other Fano manifolds, divisors Δ ≠ 0, and the K-energy side (Conjecture 1.2) are not treated.
Model: finitely many points of P¹ lie in one affine chart ℂ after a rotation, so everything is stated
for configurations z in ℂ^N. There D^(N) is cut out by s = ∏_{i<j} (z_i - z_j)^(2/(N-1)) and, by the
analytic definition (2.6), the threshold on an open U is the supremum of the c ≥ 0 such that |s|^(-2c)
is locally integrable on U. Semistable means that at most N/2 of the points coincide (the classical
GIT criterion for points on P¹).
The parent statement was only the count of pairs inside a partial diagonal.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2511_16173_c2

open MeasureTheory Topology

/-- `|s|^(-2c)` with `s = ∏_{i<j} (z_i - z_j)^(2/(N-1))`. -/
noncomputable def density (N : ℕ) (c : ℝ) (z : Fin N → ℂ) : ℝ :=
  ‖∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), (z p.1 - z p.2)‖ ^
    (-(2 * c * (2 / ((N : ℝ) - 1))))

/-- The exponents `c ≥ 0` for which the density is integrable near every point of `U`. -/
def exponents (N : ℕ) (U : Set (Fin N → ℂ)) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ x ∈ U, IntegrableAtFilter (density N c) (𝓝 x) volume}

/-- The number of indices `j` with `x_j = x_i`. -/
noncomputable def mult {N : ℕ} (x : Fin N → ℂ) (i : Fin N) : ℕ :=
  Nat.card {j : Fin N // x j = x i}

/-- The semistable locus: at most half of the points coincide. -/
def semistable (N : ℕ) : Set (Fin N → ℂ) := {x | ∀ i, 2 * mult x i ≤ N}

theorem main : ∀ N : ℕ, 2 ≤ N →
    (∀ (x : Fin N → ℂ) (m : ℕ), 2 ≤ m → (∀ i, mult x i ≤ m) → (∃ i, mult x i = m) →
      IsLUB (exponents N {x}) (((N : ℝ) - 1) / m)) ∧
    IsLUB (exponents N Set.univ) (1 - 1 / (N : ℝ)) ∧
    (4 ≤ N → IsLUB (exponents N (semistable N)) (((N : ℝ) - 1) / (N / 2 : ℕ)) ∧
      1 < 2 * (1 - 1 / (N : ℝ)) ∧
      2 * (1 - 1 / (N : ℝ)) ≤ ((N : ℝ) - 1) / (N / 2 : ℕ)) := by sorry

end OMA.S_arxiv_2511_16173_c2
