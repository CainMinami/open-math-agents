-- corrects: arxiv-2610.07102
import Mathlib

/-!
# Carousel tournaments of odd prime power order have no cyclic Hamilton decomposition

Source: https://arxiv.org/abs/2610.07102, Problem 1.2 (Hongci Liao, Yongju Peng, Guang Li and
Yingbin Ma, Oct 2026)
Credit: @pankajarm, and the source authors Hongci Liao, Yongju Peng, Guang Li and Yingbin Ma

For an odd integer n, the carousel tournament T_n is the Cayley tournament on Z_n with
connection set {1, 2, ..., (n-1)/2}: there is an arc from x to y exactly when y - x is one of
1, 2, ..., (n-1)/2. A cyclic Hamilton cycle decomposition of T_n is a Hamilton decomposition
of T_n that is invariant under translation by 1. The paper asks, as Problem 1.2: for which odd
integers n does T_n admit a cyclic Hamilton cycle decomposition? It notes that the answer is yes
when n is prime, proves yes when n = pq for primes 7 <= p < q, and leaves all other odd
composite orders open.

This edition is a partial answer to Problem 1.2. The theorem below states that for every odd
prime p and every exponent k >= 2, the tournament T_(p^k) has NO cyclic Hamilton cycle
decomposition. So the answer to Problem 1.2 is no for n = 9, 25, 27, 49, 81, 121, 125, ...
What stays open: all odd composite n that are not prime powers and are not of the form pq with
7 <= p < q (for example n = 15, 21, 35, 45, 63, 105).

The former edition (arxiv-2610.07102) stated a self-chosen yes or no reading of the open-ended
Problem 1.2, namely that every odd n >= 3 gives a yes, which is simply refuted by n = 9 and
answers nothing about which n work.

Conventions (the same as the former edition).
* Vertices are the elements of `ZMod n`. `IsArc n x y` says that (y - x), read as a residue in
  0, ..., n-1, lies between 1 and (n-1)/2.
* A Hamilton cycle is encoded by its successor permutation σ: σ is a single cycle that moves every
  vertex, and every step x to σ x is an arc of T_n.
* A Hamilton decomposition is a set F of Hamilton cycles such that every arc of T_n lies on
  exactly one cycle of F.
* Invariance under translation by 1: for every σ in F, the translated cycle
  x ↦ σ (x - 1) + 1, which is t * σ * t⁻¹ for the translation t = `Equiv.addRight 1`, is again
  in F.
-/

namespace OMA.S_arxiv_2610_07102_c2

/-- The arcs of the carousel tournament T_n: from x to y when y - x is one of 1, ..., (n-1)/2. -/
def IsArc (n : ℕ) (x y : ZMod n) : Prop :=
  (y - x).val ∈ Finset.Icc 1 ((n - 1) / 2)

/-- σ is (the successor map of) a Hamilton cycle of T_n. -/
def IsHamCycle (n : ℕ) (σ : Equiv.Perm (ZMod n)) : Prop :=
  σ.IsCycle ∧ (∀ x, σ x ≠ x) ∧ ∀ x, IsArc n x (σ x)

/-- F is a Hamilton decomposition of T_n invariant under translation by 1. -/
def IsCyclicHamDecomp (n : ℕ) (F : Set (Equiv.Perm (ZMod n))) : Prop :=
  (∀ σ ∈ F, IsHamCycle n σ) ∧
  (∀ x y, IsArc n x y → ∃! σ, σ ∈ F ∧ σ x = y) ∧
  (∀ σ ∈ F, Equiv.addRight (1 : ZMod n) * σ * (Equiv.addRight (1 : ZMod n))⁻¹ ∈ F)

/-- Problem 1.2 of arXiv 2610.07102 for odd prime powers: if p is an odd prime and k >= 2, then
the carousel tournament T_(p^k) has no cyclic Hamilton cycle decomposition. -/
theorem main :
    ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k →
      ¬ ∃ F : Set (Equiv.Perm (ZMod (p ^ k))), IsCyclicHamDecomp (p ^ k) F := by
  sorry

end OMA.S_arxiv_2610_07102_c2
