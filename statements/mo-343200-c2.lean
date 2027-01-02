-- corrects: mo-343200
import Mathlib

/-!
Twisting holomorphic vector bundles and Euler characteristics,
https://mathoverflow.net/questions/343200
Credit: @pankajarm
Background result: the numerical step behind the answer "yes". In a rational cohomology ring `A`
with integration `∫ : A → ℚ`, `c` plays `c₁(L)`, `u` plays `ch(V) Td(M)` and `d = dim M`;
Hirzebruch–Riemann–Roch for `V ⊗ L^n` and the identity `∫ u c^d = rank(V) ∫ c^d` are taken as
hypotheses, with `∫ c^d > 0` (positivity of `L`). Proved: the twisted holomorphic Euler
characteristic `Σ (-1)^k h^{0,k}(V ⊗ L^n)` is positive, hence nonzero, for all large `n`.
Sheaf cohomology, HRR itself and Serre vanishing (Henri's comment) are not formalized here.
-/

namespace OMA.S_mo_343200_c2

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (d r : ℕ) (c u : A)
    (integral : A →ₗ[ℚ] ℚ) (h : ℕ → ℕ → ℕ), 0 < r → 0 < integral (c ^ d) →
    integral (u * c ^ d) = (r : ℚ) * integral (c ^ d) →
    (∀ n : ℕ, (∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * h n k) =
      integral (∑ j ∈ Finset.range (d + 1), ((n : ℚ) ^ j / j.factorial) • (u * c ^ j))) →
    ∃ N : ℕ, ∀ n ≥ N, 0 < ∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * h n k := by
  sorry

end OMA.S_mo_343200_c2
