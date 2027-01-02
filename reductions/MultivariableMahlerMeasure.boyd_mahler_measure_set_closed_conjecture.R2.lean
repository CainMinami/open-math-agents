import FormalConjectures.Wikipedia.MultivariableMahlerMeasure
import Mathlib

/-!
# Lawton-Specialization Reduction of Boyd's Closedness Conjecture

Reduces Boyd's closedness conjecture (`IsClosed (⋃ n, intLogMahlerSet n)`) to:
- `H1`: Lawton's multivariable approximation theorem for integer polynomials, asserting that every
  multivariable logarithmic Mahler measure `m(P)` (`P ∈ ℤ[X₀, …, X_{n-1}] \ {0}`) can be
  approximated arbitrarily closely by univariate logarithmic Mahler measures `m(Q)`
  (`Q ∈ ℤ[X₀] \ {0}`), which forces `⋃ n, intLogMahlerSet n ⊆ closure (intLogMahlerSet 1)`.
- `H2`: Boyd's univariate limit-point conjecture for nonzero limits, asserting that every nonzero
  sequential limit of elements of `intLogMahlerSet 1` lies in `⋃ n, intLogMahlerSet n`.

In `main`, `H1` yields `closure (⋃ n, intLogMahlerSet n) ⊆ closure (intLogMahlerSet 1)`, the limit
point `0` is handled unconditionally via `zero_mem_intLogMahlerSet 0`, and every nonzero limit
point is settled by extracting a converging sequence in `intLogMahlerSet 1` and applying `H2`.
-/

namespace OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R2

open Filter MultivariableMahlerMeasure
open scoped Topology

/-- Lawton's multivariable approximation property over `ℤ`: every nonzero integer polynomial
`P ∈ ℤ[X₀, …, X_{n-1}]` has its logarithmic Mahler measure approximated within any `ε > 0` by a
nonzero univariate integer polynomial `Q ∈ ℤ[X₀]`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ Q : MvPolynomial (Fin 1) ℤ, Q ≠ 0 ∧
        |MvPolynomial.logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) Q) -
          MvPolynomial.logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)| < ε

/-- Boyd's univariate limit-point conjecture for nonzero limits: every nonzero limit of a sequence
in `intLogMahlerSet 1` lies in `⋃ n, intLogMahlerSet n`. -/
def H2 : Prop :=
  ∀ x : ℝ, x ≠ 0 →
    (∃ a : ℕ → ℝ, (∀ k : ℕ, a k ∈ intLogMahlerSet 1) ∧ Tendsto a atTop (𝓝 x)) →
    x ∈ ⋃ n : ℕ, intLogMahlerSet n

theorem main : H1 → H2 → type_of% @MultivariableMahlerMeasure.boyd_mahler_measure_set_closed_conjecture := by
  intro h1 h2
  have hsub : (⋃ n : ℕ, intLogMahlerSet n) ⊆ closure (intLogMahlerSet 1) := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨n, P, hP, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨Q, hQ, hdist⟩ := h1 n P hP ε hε
    refine ⟨MvPolynomial.logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) Q),
      ⟨Q, hQ, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact hdist
  have hcl : closure (⋃ n : ℕ, intLogMahlerSet n) ⊆ closure (intLogMahlerSet 1) :=
    closure_minimal hsub isClosed_closure
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact Set.mem_iUnion.mpr ⟨0, zero_mem_intLogMahlerSet 0⟩
  · exact h2 x hx0 (mem_closure_iff_seq_limit.mp (hcl hx))

end OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R2
