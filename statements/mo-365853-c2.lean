-- corrects: mo-365853
import Mathlib

/-!
Representing a continuous time-inhomogeneous Markov chain by a stochastic integral,
https://mathoverflow.net/questions/365853
Credit: @pankajarm
Background result: the representation of the chain itself is not proved here, only an elementary step of it.
`main` proves the interval construction behind the classical Skorokhod-type jump equation
`X(t) = X(0) + ∫_0^t ∫_0^M ∑_j (j - X(s-)) 1_{A_j(s, X(s-))}(u) N(ds, du)` driven by one Poisson random measure per
particle: for rates `w_j ≥ 0` (here `w_j = λ_{i,j}(μ_N(s))` at the current state `i`, and `w_i = 0`) with `∑ w_j ≤ M`,
the intervals `A_j = [∑_{k<j} w_k, ∑_{k≤j} w_k)` lie in `[0, M)`, are pairwise disjoint and have length `w_j`, so
`∫_0^M ∑_j 1_{A_j}(u) g(j) du = ∑_j w_j g(j)`: the compensator of the jump term is the (time- and measure-dependent)
generator. The Poisson random measure itself, the existence and uniqueness of solutions and
the identification of the law are not formalised.
-/

namespace OMA.S_mo_365853_c2

open MeasureTheory

/-- Left end `∑_{k<j} w_k` of the interval of the target `j`. -/
def lo {r : ℕ} (w : Fin r → ℝ) (j : Fin r) : ℝ := ∑ k ∈ Finset.univ.filter (· < j), w k

/-- The interval `A_j = [∑_{k<j} w_k, ∑_{k<j} w_k + w_j)` of heights that trigger a jump to `j`. -/
def A {r : ℕ} (w : Fin r → ℝ) (j : Fin r) : Set ℝ := Set.Ico (lo w j) (lo w j + w j)

theorem main :
    ∀ (r : ℕ) (w : Fin r → ℝ) (M : ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j ≤ M →
      (∀ j, A w j ⊆ Set.Ico 0 M) ∧
      (∀ j j', j ≠ j' → Disjoint (A w j) (A w j')) ∧
      (∀ j, volume (A w j) = ENNReal.ofReal (w j)) ∧
      (∀ g : Fin r → ℝ,
        ∫ u in Set.Ico 0 M, (∑ j, (A w j).indicator (fun _ => g j) u) = ∑ j, w j * g j) := by sorry

end OMA.S_mo_365853_c2
