-- corrects: arxiv-2012.02617
import Mathlib

/-!
# Column sums of (0,1)-matrices with given row sums: the majorization bound and its extremal matrix

Source: https://arxiv.org/abs/2012.02617
Credit: @pankajarm; problem and paper by Shmuel Onn.

Background result (the feasibility structure under line sum optimization; the Gale-Ryser
necessity direction). For a `(0,1)`-matrix `A` of size `m × n` with row sums `r`, and every
`k ≤ n`, the column sums of `A` over any `k` columns add up to at most the sum of the first `k`
entries of the conjugate vector `r* j = #{i | j < r i}`; and for every `r` with entries `≤ n`
the left-justified matrix `[j < r i]` has row sums `r` and column sums exactly `r*`, so the bound
is attained. The polynomial-time conjecture and the sufficiency direction of Gale-Ryser are not
covered.
-/

namespace OMA.S_arxiv_2012_02617_c2

/-- Row sums of a matrix. -/
def rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) : ℕ := ∑ j, A i j

/-- Column sums of a matrix. -/
def colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) : ℕ := ∑ i, A i j

/-- The conjugate vector `r* j = #{i | j < r i}`. -/
def conjugate {m n : ℕ} (r : Fin m → ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i => j.val < r i).card

theorem main : ∀ m n : ℕ,
    (∀ A : Matrix (Fin m) (Fin n) ℕ, (∀ i j, A i j ≤ 1) →
      ∀ k ≤ n, ∀ J : Finset (Fin n), J.card = k →
        ∑ j ∈ J, colSum A j ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), conjugate (rowSum A) j) ∧
    (∀ r : Fin m → ℕ, (∀ i, r i ≤ n) →
      ∃ B : Matrix (Fin m) (Fin n) ℕ, (∀ i j, B i j ≤ 1) ∧ rowSum B = r ∧
        colSum B = conjugate r) := by
  sorry

end OMA.S_arxiv_2012_02617_c2
