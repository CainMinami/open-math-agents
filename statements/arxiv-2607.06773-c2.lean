-- corrects: arxiv-2607.06773
import Mathlib

/-!
# Linear complexity in base 2 and normality to every base multiplicatively independent of 2

Source: https://arxiv.org/abs/2607.06773 (version 2), Section 1, after Theorem 1: "We do not know
whether there are numbers x with p(n, x, 2) at most linear in n that are normal to every base
multiplicatively independent of 2".

**What was wrong.** The statement was Lemma 2 of version 1 of the source, an elementary fact on the
residues of ℓ r^n modulo 2^k, which is proved there.

**What changed.** The open question above is stated, with a positive answer. Theorem 1 of the source
gives such numbers that are normal to every odd base. The conjecture of the source, that among the
numbers deterministic in base 2 normality to every base multiplicatively independent of 2 is the
typical behaviour, has no exact form there ("typical" is not defined). This is the exact question
that goes with it.

Notes.
* p(n, x, b) is the number of distinct blocks of n consecutive digits in the expansion of x in
  base b. The digit at position j ≥ 1 is ⌊b^j x⌋ mod b. These are the digits of the expansion that
  does not end with a tail of digits b - 1.
* x is simply normal to base b if each digit 0, ..., b - 1 has frequency 1/b, and normal to base b
  if it is simply normal to base b^k for every k ≥ 1.
* Two bases are multiplicatively independent if they are not both powers of the same integer. So the
  bases multiplicatively independent of 2 are the integers r ≥ 2 that are not powers of 2.
* "At most linear" means p(n, x, 2) ≤ C n for a constant C and all n ≥ 1.
* The later paper arXiv:2612.09007 gives numbers that are normal to all these bases with the bound
  2^(c n log log n / log n) for p(n, x, 2), which is not linear.
-/

open Filter Topology

namespace OMA.S_arxiv_2607_06773_c2

/-- The digit at position j ≥ 1 of the expansion of x in base b. -/
noncomputable def digit (b : ℕ) (x : ℝ) (j : ℕ) : ℤ := ⌊(b : ℝ) ^ j * x⌋ % (b : ℤ)

/-- The number p(n, x, b) of distinct blocks of n consecutive digits in base b. -/
noncomputable def complexity (n : ℕ) (x : ℝ) (b : ℕ) : ℕ :=
  Set.ncard {w : Fin n → ℤ | ∃ a : ℕ, ∀ i : Fin n, w i = digit b x (a + 1 + (i : ℕ))}

/-- Each digit has the asymptotic frequency 1/b. -/
def SimplyNormal (b : ℕ) (x : ℝ) : Prop :=
  ∀ d : ℤ, 0 ≤ d → d < (b : ℤ) →
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun j => digit b x (j + 1) = d).card : ℝ) / N)
      atTop (𝓝 (1 / (b : ℝ)))

/-- Normality to base b. -/
def NormalTo (b : ℕ) (x : ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → SimplyNormal (b ^ k) x

/-- There is a number with at most linear complexity in base 2 that is normal to every base
multiplicatively independent of 2. -/
theorem main : ∃ x : ℝ, (∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → complexity n x 2 ≤ C * n) ∧
    ∀ r : ℕ, 2 ≤ r → (∀ m : ℕ, r ≠ 2 ^ m) → NormalTo r x := by
  sorry

end OMA.S_arxiv_2607_06773_c2
