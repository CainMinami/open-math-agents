-- corrects: mo-365623
import Mathlib

/-!
# Partial sums of signed binomial coefficients: prime-power obstruction

Source: https://mathoverflow.net/questions/365623
Question by Neha Joshi-Mainali, CC BY-SA 4.0.
Credit: @connoranderson, @yhay81

The parent statement `mo-365623` asked whether every odd `i : ℕ` admits a subset
`S ⊆ Finset.Ico 1 i` with `∑ k ∈ S, (-1)^k * i.choose k = 1`, which was refuted in 4 lines
at the degenerate index `i = 1` where `Finset.Ico 1 1 = ∅`.

This corrected edition excludes the degenerate case `i = 1` and states the genuine
number-theoretic obstruction: for every prime `p` and exponent `r ≥ 1`, every interior
binomial coefficient `(p ^ r).choose k` (`1 ≤ k < p ^ r`) is divisible by `p`, so
`¬ AdmitsOne (p ^ r)`. In particular, `¬ (∀ i : ℕ, 3 ≤ i → Odd i → AdmitsOne i)`.

Not covered: characterization of non-prime-power odd `i` for which `AdmitsOne i` holds.
-/

namespace OMA.S_mo_365623_c2

/-- The partial sum selected by `S` in row `i` of the signed Pascal triangle. -/
def signedSum (i : ℕ) (S : Finset ℕ) : ℤ :=
  ∑ k ∈ S, (-1 : ℤ) ^ k * i.choose k

/-- Some choice of interior coefficients gives the requested sum. -/
def AdmitsOne (i : ℕ) : Prop :=
  ∃ S ⊆ Finset.Ico 1 i, signedSum i S = 1

theorem main :
    (∀ p r : ℕ, p.Prime → 1 ≤ r → ¬ AdmitsOne (p ^ r)) ∧
    ¬ (∀ i : ℕ, 3 ≤ i → Odd i → AdmitsOne i) := by
  sorry

end OMA.S_mo_365623_c2
