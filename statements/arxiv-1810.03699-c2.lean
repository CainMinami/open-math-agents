-- corrects: arxiv-1810.03699
import Mathlib

/-!
# The stable terms of the Kronecker F-polynomials come from the simple partitions

Source: https://arxiv.org/abs/1810.03699 (Stable Cluster Variables, Section 3.2)
Credit: @pankajarm, and the source author Grace Zhang

Eager and Franco conjecture that their C-matrix transformation makes F-polynomials converge to a
formal power series along symmetric periodic mutation sequences. This is a partial answer for the
Kronecker quiver only, proving the combinatorial core of the paper's Theorem 3.9 on the row pyramid
R_k (F_k is the partition function of R_k by Proposition 3.5): (1) in every partition that removes
some white stone, fewer black than white stones are removed; (2) for 1 ≤ n ≤ k, exactly k + 1 - n
partitions of R_k remove n white and n - 1 black stones. These give the stable coefficient a of
y₀^a y₁^(a-1). The cluster-algebra side and other quivers are not covered.
Conventions as in the former edition: a partition is (removed whites W ⊆ {0..k-1}, removed blacks
B ⊆ {0..k-2}), and black stone i can be removed only if whites i and i + 1 are removed.
-/

namespace OMA.S_arxiv_1810_03699_c2

open Finset

/-- The partitions of the row pyramid `R_k`. -/
def partitions (k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((range k).powerset ×ˢ (range (k - 1)).powerset).filter
    (fun p => ∀ i ∈ p.2, i ∈ p.1 ∧ i + 1 ∈ p.1)

theorem main :
    (∀ k : ℕ, ∀ p ∈ partitions k, p.1.Nonempty → p.2.card < p.1.card) ∧
    (∀ k n : ℕ, 1 ≤ n → n ≤ k →
      ((partitions k).filter (fun p => p.1.card = n ∧ p.2.card = n - 1)).card = k + 1 - n) := by
  sorry

end OMA.S_arxiv_1810_03699_c2
