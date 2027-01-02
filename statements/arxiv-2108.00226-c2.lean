-- corrects: arxiv-2108.00226
import Mathlib

/-!
A natural basis for intersection numbers, https://arxiv.org/abs/2108.00226
(Bertrand Eynard, Danilo Lewański).

Question (Conjecture 1.3): write the generating polynomial A_{g,n}(x_1, ..., x_n) = Σ_d <τ_{d_1} ... τ_{d_n}>_g x_1^{d_1} ... x_n^{d_n}
of intersection numbers of ψ-classes in the elementary symmetric polynomials e_1, ..., e_n. "We conjecture that A_{g,n} can
have at most g factors e_i, with i > 1, in its expansion."

Partial answer, for every genus g and every n with 2g - 2 + n > 0: A_{g,n} has an expansion in e_1, ..., e_n, and in any such
expansion every monomial with non-zero coefficient has
(1) at most 1 + floor((3g-3)/2) factors e_i with i > 1, for every g ≥ 1;
(2) at most g such factors if g ≤ 2, which is the conjecture for g = 0, 1, 2.
Open here: the bound g for g ≥ 3, where (1) gives 4, 5, 7, ... for g = 3, 4, 5, ... Part (2) is Corollary 3.2 of the paper and (1) follows
from its Lemma 3.1; the authors also verify the conjecture for g ≤ 7 and for n ≤ 3.

Modelling: g is fixed and c n d stands for <τ_{d_1} ... τ_{d_n}>_g. The only properties of the intersection numbers used are their
symmetry and the string equation, taken as hypotheses (`IsStringSystem`); they hold for the intersection numbers by Witten's work.
So the theorem is about every such system, and in particular about the intersection numbers, which are not constructed here.
The parent only stated the dual Cauchy identity, which does not mention intersection numbers.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2108_00226_c2

open MvPolynomial

/-- Genus `g` correlators `c n d = <τ_{d_1} ... τ_{d_n}>_g`: symmetric, with the string equation
`<τ_0 τ_{d_1} ... τ_{d_n}>_g = Σ_i <τ_{d_1} ... τ_{d_i - 1} ... τ_{d_n}>_g` whenever `2g - 2 + n > 0`. -/
structure IsStringSystem (g : ℕ) (c : (n : ℕ) → (Fin n → ℕ) → ℚ) : Prop where
  symm : ∀ n (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ), c n (d ∘ σ) = c n d
  string : ∀ n (d : Fin n → ℕ), 3 ≤ 2 * g + n →
    c (n + 1) (Fin.cons 0 d) = ∑ i, if d i = 0 then 0 else c n (Function.update d i (d i - 1))

/-- The amplitude `A_{g,n}`: the sum runs over all `d` with `d_1 + ... + d_n = 3g - 3 + n`. -/
noncomputable def amplitude (g : ℕ) (c : (n : ℕ) → (Fin n → ℕ) → ℚ) (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ d ∈ Finset.piAntidiag Finset.univ (3 * g + n - 3), C (c n d) * ∏ i, X i ^ d i

/-- `q` is an expansion of `A` in elementary symmetric polynomials; the variable `i` of `q` stands for `e_{i+1}`. -/
def IsExpansion {n : ℕ} (q A : MvPolynomial (Fin n) ℚ) : Prop :=
  aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) q = A

/-- The number of factors `e_i` with `i > 1`, with multiplicity, in the monomial `μ`. -/
def higherFactors {n : ℕ} (μ : Fin n →₀ ℕ) : ℕ := ∑ i, if i.val = 0 then 0 else μ i

theorem main : ∀ (g : ℕ) (c : (n : ℕ) → (Fin n → ℕ) → ℚ), IsStringSystem g c →
    ∀ n : ℕ, 3 ≤ 2 * g + n →
      (∃ q, IsExpansion q (amplitude g c n)) ∧
      ∀ q, IsExpansion q (amplitude g c n) → ∀ μ ∈ q.support,
        (1 ≤ g → higherFactors μ ≤ 1 + (3 * g - 3) / 2) ∧ (g ≤ 2 → higherFactors μ ≤ g) := by sorry

end OMA.S_arxiv_2108_00226_c2
