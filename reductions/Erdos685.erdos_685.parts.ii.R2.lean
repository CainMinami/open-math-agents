import FormalConjectures.ErdosProblems.«685»

/-!
# Square-Root Threshold Decoupling of Erdos Problem 685 (Part ii)

Decouples the polylogarithmic lower exponent `c` from the upper exponent gap `ε` by splitting
the binomial index `k` at `n^(1/2)`: the lower regime `(log n)^c ≤ k ≤ n^(1/2)` is independent
of `ε`, and the upper regime `n^(1/2) ≤ k ≤ n^(1 - ε)` is independent of `c`.
-/

namespace OMA.R_Erdos685_erdos_685_parts_ii_R2

open Filter Erdos685
open scoped ArithmeticFunction.omega

/-- Lower regime `(log n)^c ≤ k ≤ n^(1/2)`, independent of the upper cutoff `ε`. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    Real.log (n : ℝ) ^ c ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) →
      |(ω (n.choose k) : ℝ) - (k : ℝ) * primeRecipSum k n| ≤
        δ * ((k : ℝ) * primeRecipSum k n)

/-- Upper regime `n^(1/2) ≤ k ≤ n^(1 - ε)`, independent of the lower polylog exponent `c`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      |(ω (n.choose k) : ℝ) - (k : ℝ) * primeRecipSum k n| ≤
        δ * ((k : ℝ) * primeRecipSum k n)

theorem main : H1 → H2 → type_of% @Erdos685.erdos_685.parts.ii := by
  intro h1 h2
  rcases h1 with ⟨c, hc, hlow⟩
  refine ⟨c, hc, fun ε hε δ hδ => ?_⟩
  filter_upwards [hlow δ hδ, h2 ε hε δ hδ] with n hn1 hn2 k hklo hkhi
  rcases le_total (k : ℝ) ((n : ℝ) ^ (1 / 2 : ℝ)) with hle | hge
  · exact hn1 k hklo hle
  · exact hn2 k hge hkhi

end OMA.R_Erdos685_erdos_685_parts_ii_R2
