-- corrects: arxiv-2005.08617
import Mathlib

/-!
On the strength of general polynomials, https://arxiv.org/abs/2005.08617 (Arthur Bik, Alessandro Oneto)

The question: a slice decomposition writes a form `f` of degree `d` as a sum of products `l g` with `l` linear;
a strength decomposition writes `f` as a sum of reducible forms. Slice rank and strength are the minimal
lengths. "We conjecture that equality holds for general forms."

Partial answer: `main` proves the equality in few variables or small degree.
(1) In degrees 2 and 3, over any field and in any number of variables, strength = slice rank for every form.
(2) Over an algebraically closed field, a form of degree `d ≥ 2` in `n ≥ 2` variables has a slice
    decomposition of length `n - 1`, and its strength is at most its slice rank.
(3) For `n = 2`, every nonzero form of degree `d ≥ 2` has strength = slice rank = 1.
(4) For `n = 3`, every irreducible form of degree `d ≥ 2` has strength = slice rank = 2.
So in three variables the conjecture holds in every degree `d ≥ 2` with "irreducible" as the genericity condition; that
irreducible ternary forms contain a nonempty Zariski open set is standard and not part of `main`. Four or more
variables in degree at least 4 are not treated.

All of these cases are easy or known: (1) is immediate from the definitions, (2) uses a zero of `f` and is,
like (3), Example 2.3 of the paper; the paper lists three variables in degree at least 4 as known (Szabó). The
paper itself settles degrees up to 7 and degree 9 in all numbers of variables, by deeper methods.
The parent statement was Proposition 2.7 of the paper (slice rank of a product), without strength.
Credit: @pankajarm
-/

open MvPolynomial

namespace OMA.S_arxiv_2005_08617_c2

/-- `f` is a sum of `r` products of a linear form and a form of degree `d - 1`. -/
def HasSlice {K : Type} [Field K] {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ l g : Fin r → MvPolynomial (Fin n) K,
    (∀ i, (l i).IsHomogeneous 1 ∧ (g i).IsHomogeneous (d - 1)) ∧ f = ∑ i, l i * g i

/-- `f` is a sum of `r` products of two forms of positive degrees with sum `d`. -/
def HasStrength {K : Type} [Field K] {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ (e : Fin r → ℕ) (a b : Fin r → MvPolynomial (Fin n) K),
    (∀ i, 0 < e i ∧ e i < d ∧ (a i).IsHomogeneous (e i) ∧ (b i).IsHomogeneous (d - e i)) ∧
      f = ∑ i, a i * b i

/-- Slice rank of a form `f` of degree `d`. -/
noncomputable def sliceRank {K : Type} [Field K] {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin n) K) : ℕ :=
  sInf {r | HasSlice d f r}

/-- Strength of a form `f` of degree `d`. -/
noncomputable def strength {K : Type} [Field K] {n : ℕ} (d : ℕ) (f : MvPolynomial (Fin n) K) : ℕ :=
  sInf {r | HasStrength d f r}

theorem main :
    (∀ (K : Type) [Field K] (n d : ℕ) (f : MvPolynomial (Fin n) K), d = 2 ∨ d = 3 →
      f.IsHomogeneous d → strength d f = sliceRank d f) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (f : MvPolynomial (Fin n) K), 2 ≤ n → 2 ≤ d →
      f.IsHomogeneous d → HasSlice d f (n - 1) ∧ strength d f ≤ sliceRank d f) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) (f : MvPolynomial (Fin 2) K), 2 ≤ d →
      f.IsHomogeneous d → f ≠ 0 → strength d f = 1 ∧ sliceRank d f = 1) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (d : ℕ) (f : MvPolynomial (Fin 3) K), 2 ≤ d →
      f.IsHomogeneous d → Irreducible f → strength d f = 2 ∧ sliceRank d f = 2) := by sorry

end OMA.S_arxiv_2005_08617_c2
