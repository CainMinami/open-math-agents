-- corrects: arxiv-2012.05118
import Mathlib

/-!
Random Walks on the Symmetric Group: Cutoff for One-sided Transposition Shuffles,
https://arxiv.org/abs/2012.05118 (Oliver Matheau-Raven, PhD thesis)

Question. "We conjecture that this result [total-variation cutoff] extends to the biased one-sided
transposition shuffles and the random transposition shuffle on the hyperoctahedral group."
For the biased shuffles on the symmetric group, the ones treated here, cutoff is conjectured in Conjectures 3.6.20
and 3.6.22 for general weights with w(j)/j monotone; the thesis proves it for certain weights.

Background result (a crude lower bound). `main` says: for every n and every choice of weights w,
the biased one-sided transposition shuffle on n cards (at each step position j is picked with
probability w j, then i ≤ j uniformly among the j + 1 positions up to j, and the cards at i, j
are swapped) after t steps has total-variation distance at least (1 - n^(2t)/n!)/2 from the
uniform distribution. The argument only counts the permutations reachable in t steps, so it
gives a mixing time of order n/2 at least, far below the n log n at which the unbiased shuffle has
its cutoff. Cutoff, and the hyperoctahedral case, are not covered. This is a standard counting bound.

Model. Distributions are real functions on `Equiv.Perm (Fin n)`; step t+1 multiplies on the right
by a random swap; `tv p = (1/2) Σ_σ |p σ - 1/n!|`. The weights need not be normalised, the
bound holds for any real w. The parent stated an auxiliary harmonic-number inequality.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2012_05118_c2

open Equiv

/-- One step of the biased one-sided transposition shuffle with position weights `w`. -/
noncomputable def step (n : ℕ) (w : Fin n → ℝ) (ρ : Perm (Fin n)) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin n, if i ≤ j ∧ ρ = swap i j then w j / ((j : ℝ) + 1) else 0

/-- The distribution after `t` steps, started at the identity. -/
noncomputable def law (n : ℕ) (w : Fin n → ℝ) : ℕ → Perm (Fin n) → ℝ
  | 0 => fun σ => if σ = 1 then 1 else 0
  | t + 1 => fun σ => ∑ τ : Perm (Fin n), law n w t τ * step n w (τ⁻¹ * σ)

/-- Total-variation distance from the uniform distribution. -/
noncomputable def tv {n : ℕ} (p : Perm (Fin n) → ℝ) : ℝ :=
  (1 / 2) * ∑ σ : Perm (Fin n), |p σ - 1 / (n.factorial : ℝ)|

theorem main : ∀ (n : ℕ) (w : Fin n → ℝ) (t : ℕ),
    (1 - ((n : ℝ) ^ (2 * t)) / (n.factorial : ℝ)) / 2 ≤ tv (law n w t) := by sorry

end OMA.S_arxiv_2012_05118_c2
