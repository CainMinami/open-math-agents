-- corrects: mo-484024
import Mathlib
namespace OMA.S_mo_484024_c2
open Filter Finset
/-! Green, Roth's theorem in the primes, Lemma 6.1, from (6.1) to the
display before (6.2). A is the finite truncation of A₀. The estimate
holds uniformly for all such truncations, even allowing progressions.
We take n sufficiently large for fixed α, as (6.1) occurs infinitely often. -/
theorem main : ∀ α : ℝ, 0 < α → ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, (∀ p ∈ A, Nat.Prime p ∧ p ≤ n) →
    α * n / Real.log n < A.card →
    let W := ⌊Real.log (Real.log n) / 4⌋₊
    let m := ∏ p ∈ (range (W + 1)).filter Nat.Prime, p
    α * n / 2 < ∑ b ∈ (range m).filter (fun b => Nat.Coprime b m),
      ∑ p ∈ A.filter (fun p => p % m = b), Real.log p := by
  sorry
end OMA.S_mo_484024_c2
