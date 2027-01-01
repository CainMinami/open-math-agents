-- corrects: oeis-a123725
import Mathlib

/-!
# A123725: dyadic convergents of the lacunary series

Source: https://oeis.org/A123725 (comments and formula), A073089 and A123726.
Reviews #164054, #115160 and #381310 identify the missing conjecture.
The original edition compared a finite table with itself.

Strip the factors of two from each positive index. At depth k the
magnitude before division by x is ((k+2)/(k+1)^2)^s. The sign for odd
part 1 mod 4 is positive at depth zero and negative otherwise. For odd
part 3 mod 4 it is reversed. This is the entry's sign rule A073089.
The tail matrix of [1; q₁, ..., qₘ] has first column (D, N-D), so
the convergent is 1 + (N-D)/D. This convention works even if some
earlier denominator vanishes.
-/

namespace OMA.S_oeis_a123725_c2

noncomputable def base (s x : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else -1) * (((k:ℝ)+2) / ((k:ℝ)+1)^2)^s / x

noncomputable def q (s x : ℝ) (k i : ℕ) : ℝ :=
  if i = 0 then 0 else if i % 2 = 0 then q s x (k+1) (i/2)
  else if i % 4 = 1 then base s x k else -base s x k
termination_by i
decreasing_by omega

noncomputable def block (s x : ℝ) (n : ℕ) :=
  (List.range' 1 (2^n - 1)).map (q s x 0)

noncomputable def tailMatrix (l : List ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (l.map fun z => !![z, 1; 1, 0]).prod

theorem main : ∀ s x : ℝ, x ≠ 0 → ∀ n : ℕ,
    let M := tailMatrix (block s x n)
    M 0 0 ≠ 0 ∧ 1 + M 1 0 / M 0 0 =
      ∑ k ∈ Finset.range (n+1), x^(2^k-1 : ℕ) / ((k:ℝ)+1)^s := by
  sorry

end OMA.S_oeis_a123725_c2
