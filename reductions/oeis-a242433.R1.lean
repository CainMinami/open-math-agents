import OMAStatements.S_oeis_a242433
import Mathlib

/-!
# A242433: the two constants, a Landau count, and the Pell proportion

Stevenhagen's formula `f n ~ (6/π^2) P K n / √(log n)` is split into four parts.

* `H1`: the partial products that define the Pell constant `P` converge.
* `H2`: the partial products that define the Landau-Ramanujan constant `K` converge.
* `H3`: a Landau-type count. The squarefree `d ≤ n` with no prime factor `≡ 3 (mod 4)`
  number `~ (6/π^2) K n / √(log n)`. Their Dirichlet series equals the series of sums of
  two squares times `1/ζ(2s)`, and `1/ζ(2) = 6/π^2`.
* `H4`: the Koymans-Pagano theorem. A proportion `P` of those `d` have a solvable
  negative Pell equation, so `f n ~ P` times that count.
-/

namespace OMA.R_oeis_a242433_R1

open Filter Topology OMA.S_oeis_a242433

/-- The partial products of the Pell constant converge. -/
def H1 : Prop := ∃ P : ℝ,
    Tendsto (fun N : ℕ => 1 - ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)))
      atTop (𝓝 P)

/-- The partial products of the Landau-Ramanujan constant converge. -/
def H2 : Prop := ∃ K : ℝ,
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 K)

/-- Landau-type asymptotic for squarefree `d` with no prime factor `≡ 3 (mod 4)`. -/
def H3 : Prop := ∀ K : ℝ,
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 K) →
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {d : ℕ // 1 ≤ d ∧ d ≤ n ∧ Squarefree d ∧
        ∀ q : ℕ, q.Prime → q ∣ d → q % 4 ≠ 3} : ℝ))
      (fun n : ℕ => 6 / Real.pi ^ 2 * K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

/-- Koymans-Pagano: the negative Pell equation is solvable for a proportion `P`. -/
def H4 : Prop := ∀ P : ℝ,
    Tendsto (fun N : ℕ => 1 - ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)))
      atTop (𝓝 P) →
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
      (fun n : ℕ => P * (Nat.card {d : ℕ // 1 ≤ d ∧ d ≤ n ∧ Squarefree d ∧
        ∀ q : ℕ, q.Prime → q ∣ d → q % 4 ≠ 3} : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a242433.main := by
  rintro ⟨P, hP⟩ ⟨K, hK⟩ h3 h4
  refine ⟨P, K, hP, hK, ?_⟩
  have e5 := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => P) (l := atTop)).mul (h3 K hK)
  refine ((h4 P hP).trans e5).congr_right (Eventually.of_forall fun n => ?_)
  simp only [Pi.mul_apply]
  ring

end OMA.R_oeis_a242433_R1
