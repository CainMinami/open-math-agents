-- corrects: arxiv-2011.07582
import Mathlib

/-!
Factorials (mod p) and the average of modular mappings, https://arxiv.org/abs/2011.07582
(Cristian Cobeli and Alexandru Zaharescu)

Question. For random maps the proportion of values attained exactly k times tends to the Poisson
law λ^k e^{-λ}/k!; "We conjecture that this is the behavior of the factorial mapping modulo a
prime", i.e. of j ↦ j! (mod p) on 1 ≤ j ≤ p - 1.

Background result. `main` proves two exact facts on this factorial map, for every prime p ≥ 5:
the reflection law j! · (p-1-j)! ≡ (-1)^(j+1) (mod p) for 0 ≤ j ≤ p - 1 (from Wilson's theorem),
and the map is not onto the nonzero residues: some r ≢ 0 (mod p) equals no j! with
1 ≤ j ≤ p - 1 (since 1! ≡ (p-2)! ≡ 1). So the factorial map is not a permutation of the nonzero
residues, as the random-map model predicts. The Poisson limit itself is not covered and stays open.
These are standard facts. The parent stated the paper's identity (4) for random maps, which has
no factorials in it. Credit: @pankajarm
-/

namespace OMA.S_arxiv_2011_07582_c2

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∀ j : ℕ, j ≤ p - 1 →
      ((j.factorial : ℕ) : ZMod p) * (((p - 1 - j).factorial : ℕ) : ZMod p) = (-1) ^ (j + 1)) ∧
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ p - 1 → ((j.factorial : ℕ) : ZMod p) ≠ r := by
  sorry

end OMA.S_arxiv_2011_07582_c2
