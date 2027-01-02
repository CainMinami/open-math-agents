-- corrects: arxiv-1907.09722
import Mathlib

/-!
An analogue of chromatic bases and p-positivity of skew Schur Q-functions
(S. Cho, J. Huh, S.-Y. Nam), https://arxiv.org/abs/1907.09722
Credit: @Harry-Jing

What the source asks. The paper asks which skew Schur Q-functions are p-positive (nonnegative
coefficients in the power sum basis). It shows that only ribbons can be, finds a family of
p-positive ribbons built from basic blocks, and conjectures (Conjecture 4.9 of the arXiv version,
label `necessary`) that a connected ribbon D with p-positive ribbon Schur Q-function r_D is
always a basic block or an iterated composition of transpositions of a basic block.

What this edition states: a PARTIAL answer (kind B), namely the case of the conjecture that the
paper itself settles right after stating it. For a connected ribbon with row lengths
al = (al_1, ..., al_l) and an odd number n of boxes:
  (1) the coefficient of p_n in r_al is (-1)^(l+1) * 2 / n   (Lemma 4.10 (b) of the paper);
  (2) hence, if the number l of rows is even, r_al is NOT p-positive
      (the theorem following Remark 4.12, Theorem 4.13 in the arXiv numbering).
Every basic block with an odd number of boxes has an odd number of rows (1, 3, n - 2 or n), so
the hypothesis that D is not a basic block in the paper's theorem is automatic and is omitted.
This is the result of Cho, Huh and Nam, https://arxiv.org/abs/1907.09722, Section 4.2.

What the earlier statement got wrong: it stated the power sum expansion of the near chromatic
symmetric function of a star (Proposition 3.5 (b)), which says nothing about p-positivity of
Schur Q-functions.

What is NOT covered: Conjecture 4.9 itself, which stays open (the paper verifies it by computer
up to 12 boxes). Ribbons with an even number of boxes, and ribbons with an odd number of boxes
and an odd number of rows (the paper's last theorem treats some of them), are not covered; nor
are the positive results (Theorems 4.7 and 4.8) or the reduction to ribbons (Proposition 4.2).

Conventions.
* The algebra of symmetric functions over the rationals is the polynomial algebra in the power
  sums p_1, p_2, p_3, ...; it is modelled by `MvPolynomial ℕ ℚ`, the variable `X k` standing for
  p_k (the variable `X 0` never occurs). The power sum products p_la are the monomials, so
  p-positive means: every coefficient is nonnegative.
* q_n is given by formula (2.2) of the paper (Proposition 2.2, from Macdonald):
  q_n = sum over partitions la of n into odd parts of 2^(length la) / z_la * p_la.
* A connected ribbon is a composition, encoded as a list of positive naturals (row lengths from
  top to bottom). The ribbon Schur Q-function is NOT introduced through marked shifted tableaux
  but through the formula the paper quotes as Proposition 2.4, equation (2.6) (Barekat and van
  Willigenburg, Proposition 3.3), which is also the formula its proofs use:
  r_al = (-1)^(length al) * sum over coarsenings ga of al of (-1)^(length ga) * q_(ga_1) * q_(ga_2) * ...
  where a coarsening adds up consecutive parts.
-/

namespace OMA.S_arxiv_1907_09722_c2

open MvPolynomial

/-- The number `z_la = prod_i i^(m_i) * (m_i)!`, where `m_i` is the multiplicity of the part `i`
in the partition `la`. -/
def zee {n : ℕ} (la : n.Partition) : ℕ :=
  ∏ i ∈ la.parts.toFinset, i ^ la.parts.count i * (la.parts.count i).factorial

/-- The power sum product `p_la = prod_i p_(la_i)`, with `X k` standing for `p_k`. -/
noncomputable def powerSum {n : ℕ} (la : n.Partition) : MvPolynomial ℕ ℚ :=
  (la.parts.map X).prod

/-- The Schur Q-function of one row, `q_n = sum_(la in OP(n)) 2^(length la) / z_la * p_la`,
the sum being over the partitions of `n` into odd parts (formula (2.2) of the paper);
`q_0 = 1`. -/
noncomputable def q (n : ℕ) : MvPolynomial ℕ ℚ :=
  ∑ la ∈ Nat.Partition.odds n,
    C ((2 : ℚ) ^ Multiset.card la.parts / (zee la : ℚ)) * powerSum la

/-- `coarsenAux a l` lists the coarsenings of the composition `a :: l`: at each of the
junctions between consecutive parts, either cut (the current block `a` is closed) or merge
(the next part is added to the current block). -/
def coarsenAux : ℕ → List ℕ → List (List ℕ)
  | a, [] => [[a]]
  | a, b :: l => (coarsenAux b l).map (fun g => a :: g) ++ coarsenAux (a + b) l

/-- All coarsenings of a composition (each exactly once): the compositions obtained by adding
up consecutive parts. A composition of length `l` has `2^(l-1)` of them. -/
def coarsenings : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => coarsenAux a l

/-- The ribbon Schur Q-function of the ribbon with row lengths `al`, by formula (2.6) of the
paper: `r_al = (-1)^(length al) * sum_(ga coarsening of al) (-1)^(length ga) * prod_i q_(ga_i)`. -/
noncomputable def ribbonQ (al : List ℕ) : MvPolynomial ℕ ℚ :=
  ((coarsenings al).map
    (fun g => (-1 : MvPolynomial ℕ ℚ) ^ (al.length + g.length) * (g.map q).prod)).sum

/-- `f` is p-positive: all its coefficients in the power sum products are nonnegative. -/
def PPositive (f : MvPolynomial ℕ ℚ) : Prop :=
  ∀ m : ℕ →₀ ℕ, 0 ≤ f.coeff m

theorem main : ∀ al : List ℕ, (∀ a ∈ al, 0 < a) → Odd al.sum →
    (ribbonQ al).coeff (Finsupp.single al.sum 1)
        = (-1 : ℚ) ^ (al.length + 1) * 2 / (al.sum : ℚ) ∧
      (Even al.length → ¬ PPositive (ribbonQ al)) := by
  sorry

end OMA.S_arxiv_1907_09722_c2
