-- corrects: arxiv-1906.05614
import Mathlib

/-!
# The threshold for the asymmetric random Rado property

Source: Elad Aigner-Horev and Yury Person, *An Asymmetric Random Rado Theorem: 1-statement*,
https://arxiv.org/abs/1906.05614v2, Section 1, Conjecture 1.5.

Quote: "Let A_1, ..., A_r be r Rado matrices satisfying m(A_1) ≥ m(A_2) ≥ ... ≥ m(A_r). There exist
constants 0 < c < C such that the following holds: lim P([n]_p → (A_1, ..., A_r)) = 1 if
p ≥ C n^(-1/m(A_1, A_2)), and 0 if p ≤ c n^(-1/m(A_1, A_2))."

**What was wrong.** `IsRadoMatrix` accepted a matrix with no rows. The empty system of two unknowns
has every pair of distinct integers as a solution and density `1`, and the 0-statement fails for
it. That is not a system of equations, and it was the only content of the disproof.

**What changed.** `IsRadoMatrix` now asks for at least one equation, `0 < l`. Nothing else is
changed.

Notes.
* The paper proves the 1-statement (Theorem 1.4). The 0-statement is the open part. The statement
  keeps both, as in the conjecture.
* A Rado matrix is a partition-regular matrix of full row rank with a solution whose entries are
  distinct. With `l ≥ 1` this forces `k ≥ l + 2`, so that `m(A) > 1` and no denominator is zero.
* The entries of a solution in the random set are distinct, as in the solution hypergraphs of the
  proof. Otherwise `x + y = 2z` would be solved by a single integer.
* The complement of `W` is used for the second rank in `m(A)` and `m(A, B)`, as in (1.1) and
  Definition 1.3.
-/

namespace OMA.S_arxiv_1906_05614_c2

open scoped BigOperators
open Filter

abbrev PositiveNat := {a : ℕ // 0 < a}

def Solves {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (x : Fin k → ℕ) : Prop :=
  ∀ i : Fin l, ∑ j : Fin k, A i j * (x j : ℤ) = 0

noncomputable def rationalRank {V W : Type} [Fintype W] (A : Matrix V W ℤ) : ℕ :=
  (A.map fun a => (a : ℚ)).rank

/-- At least one equation, full row rank, a solution with distinct entries, partition regular. -/
def IsRadoMatrix {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) : Prop :=
  0 < l ∧ 2 ≤ k ∧ rationalRank A = l ∧
    (∃ x : Fin k → PositiveNat, Function.Injective x ∧ Solves A (fun j => (x j).val)) ∧
    (∀ (q : ℕ), 0 < q → ∀ color : PositiveNat → Fin q,
      ∃ (i : Fin q) (x : Fin k → PositiveNat),
        Solves A (fun j => (x j).val) ∧ ∀ j, color (x j) = i)

/-- Keep the columns indexed by the complement of W when taking the second rank. -/
noncomputable def projectedDimension {l k : ℕ}
    (A : Matrix (Fin l) (Fin k) ℤ) (W : Finset (Fin k)) : ℝ :=
  let complement := A.submatrix (fun i : Fin l => i)
    (fun j : {j : Fin k // j ∉ W} => j.val)
  (W.card : ℝ) - rationalRank A + rationalRank complement

noncomputable def density {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) : ℝ :=
  sSup {v : ℝ | ∃ W : Finset (Fin k), 2 ≤ W.card ∧
    v = ((W.card : ℝ) - 1) / (projectedDimension A W - 1)}

noncomputable def asymmetricDensity {l k l' k' : ℕ}
    (A : Matrix (Fin l) (Fin k) ℤ) (B : Matrix (Fin l') (Fin k') ℤ) : ℝ :=
  sSup {v : ℝ | ∃ W : Finset (Fin k), 2 ≤ W.card ∧
    v = (W.card : ℝ) / (projectedDimension A W - 1 + (density B)⁻¹)}

/-- Represent [n] by Fin n, with a vertex of index v carrying the integer v + 1. -/
def HasAsymmetricRadoProperty {r n : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (X : Finset (Fin n)) : Prop :=
  ∀ color : {v : Fin n // v ∈ X} → Fin r,
    ∃ (i : Fin r) (x : Fin (cols i) → {v : Fin n // v ∈ X}),
      Function.Injective x ∧ Solves (A i) (fun j => (x j).val.val + 1) ∧
      ∀ j, color (x j) = i

noncomputable def radoProbability {r : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ X : Finset (Fin n),
    if HasAsymmetricRadoProperty A X then p ^ X.card * (1 - p) ^ (n - X.card) else 0

/-- Conjecture 1.5 of arXiv:1906.05614. -/
theorem main : ∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ)
    (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ),
    (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0)) := by
  sorry

end OMA.S_arxiv_1906_05614_c2
