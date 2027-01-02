-- corrects: oeis-a185392
import Mathlib

/-!
A185392 points to the explicit conjecture in https://oeis.org/A206911.
We use its harmonic sums and logarithms, both indexed from 1.
For n ≥ 1 the rank of H_n includes n harmonic sums up to H_n and
one place for each integer m ≥ 2 with log m < H_n. The latter count
is ⌈exp H_n⌉ - 2, using strict comparison even at an integral endpoint.
-/
namespace OMA.S_oeis_a185392_c2
open Filter Topology

noncomputable def rank (n : ℕ) : ℕ :=
  n + ⌈Real.exp (harmonic n : ℝ)⌉₊ - 2

noncomputable def gap (i : ℕ) : ℕ := rank (i + 2) - rank (i + 1)

noncomputable def countGap (d N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => gap i = d)).card

theorem main : (∀ i : ℕ, gap i = 2 ∨ gap i = 3) ∧
    ∃ L : ℝ, 3.5 < L ∧ L < 3.6 ∧
      Tendsto (fun N => (countGap 3 N : ℝ) / countGap 2 N) atTop (𝓝 L) := by sorry

end OMA.S_oeis_a185392_c2
