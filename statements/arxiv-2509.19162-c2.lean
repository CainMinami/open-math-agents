-- corrects: arxiv-2509.19162
import Mathlib

/-!
# Question 2 for 3 × 3 unitriangular matrices: the diameter of U(3, Z/mZ) is 2⌊m/2⌋ for m ≥ 20

Source: https://arxiv.org/abs/2509.19162 (A. Chervov, D. Fedoriaka, E. Konstantinova, A. Naumov and the
CayleyPy collaboration, CayleyPy Growth, v2), Section 3.9 and Conjecture 8.
Credit: @pankajarm

The site's question 2 reads: For the group of upper unitriangular matrices over Z/pZ, does the diameter
depend linearly on p? This would improve results of J. S. Ellenberg. See the paper for the generators and
the exact form. The paper (Section 3.9) takes the generators E ± E_{i,i+1} (fundamental roots), reports
that for n = 3 and m = 8, ..., 50 the diameter equals 2⌊m/2⌋, and states Conjecture 8: for large enough m
(depending on n) the diameter of U(n, Z/mZ) in the fundamental, undirected case is (n - 1)⌊m/2⌋.

This edition answers question 2 for n = 3, in the paper's exact form, for every modulus m ≥ 20 (so for
every prime p ≥ 23, where the diameter is p - 1). `IsUnitriangular` describes U(3, Z/mZ) inside the 3 × 3
matrices over `ZMod m`, and `fundGens m` is the inverse-closed set of the four matrices E ± E_{12},
E ± E_{23}. The Cayley graph has an edge g → g s for s in `fundGens m`, so the distance from the identity
to g is the least length of a word in `fundGens m` whose product is g; the graph is vertex-transitive, so
its diameter is the largest such distance. `main` says this diameter is exactly 2 (m / 2): every element
of U(3, Z/mZ) is the product of a word of length at most 2 (m / 2), and some element (the one with
entries m / 2 above the diagonal and 0 in the corner) is the product of no shorter word. The upper
bound uses words that follow a staircase path of the projection to (Z/mZ)², whose signed area sweeps a
full interval of residues; the lower bound is the abelianization bound the paper mentions.

This is a partial answer to question 2: it settles n = 3 only. The cases n ≥ 4, the moduli 8 ≤ m < 20
(which the paper checked by computer), the other three generator choices of Conjecture 8 and questions 1
and 3 are not stated here.

Earlier edition. The parent arxiv-2509.19162 states question 1 (Conjecture 7, the bound n²/2 + 4n for
S_n and A_n), formalized by AkiRA-COM-FP in PR 55917; Alireza disproved it in PR 70278 (a counterexample
in S_61), confirmed in the community review of issue 144551 (reported by ricakristian11, confirmed by
jswiergo and jwiedeman). Its main is false, so it is not kept as a conjunct here; this edition is new in
full and touches only question 2.

Earlier work. J. S. Ellenberg, A sharp diameter bound for an upper triangular matrix group (senior thesis,
Harvard, 1993), and J. S. Ellenberg and J. Tymoczko, A sharp diameter bound for unipotent groups of
classical type over Z/pZ (2005, https://arxiv.org/abs/math/0510506), show that the diameter of U(n, Z/pZ)
is within a constant factor of np + n² log p; for fixed n = 3 that already gives linear order in p, not
the exact value 2⌊m/2⌋. The exact value for n = 3 is the paper's computation (m = 8 to 50) and conjecture.
The exact word metric of the infinite discrete Heisenberg group (S. Blachère, Word distance on the discrete
Heisenberg group, Colloq. Math. 95, 2003) is a related result, not used. No earlier proof of the exact
value for all large m and no Lean proof was found.
-/

namespace OMA.S_arxiv_2509_19162_c2

/-- `M` lies in U(3, Z/mZ): ones on the diagonal and zeros below it. -/
def IsUnitriangular {m : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod m)) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0

/-- The fundamental-root generators E + E_{12}, E - E_{12}, E + E_{23}, E - E_{23}. -/
def fundGens (m : ℕ) : Set (Matrix (Fin 3) (Fin 3) (ZMod m)) :=
  {!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, -1, 0; 0, 1, 0; 0, 0, 1],
   !![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, -1; 0, 0, 1]}

/-- For every m ≥ 20 the undirected Cayley graph of U(3, Z/mZ) with the fundamental-root generators
has diameter exactly 2 (m / 2). -/
theorem main : ∀ m : ℕ, 20 ≤ m →
    (∀ g : Matrix (Fin 3) (Fin 3) (ZMod m), IsUnitriangular g →
      ∃ w : List (Matrix (Fin 3) (Fin 3) (ZMod m)),
        (∀ s ∈ w, s ∈ fundGens m) ∧ w.prod = g ∧ w.length ≤ 2 * (m / 2)) ∧
    ∃ g : Matrix (Fin 3) (Fin 3) (ZMod m), IsUnitriangular g ∧
      ∀ w : List (Matrix (Fin 3) (Fin 3) (ZMod m)),
        (∀ s ∈ w, s ∈ fundGens m) → w.prod = g → 2 * (m / 2) ≤ w.length := by sorry

end OMA.S_arxiv_2509_19162_c2
