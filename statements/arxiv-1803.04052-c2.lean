-- corrects: arxiv-1803.04052
import Mathlib

/-!
Bounded differences for the longest common subsequence, https://arxiv.org/abs/1803.04052
Credit: @pankajarm

Background result for the variance problem of the LCS length L_n named in the source (Işlak and
Özdemir). Words of length n over the alphabet Fin a are functions Fin n → Fin a; `lcs X Y` is the
largest k ≤ n with strictly increasing index tuples i, j : Fin k → Fin n and X (i l) = Y (j l).
main proves that lcs is symmetric and changes by at most 1 when one letter of either word is
changed. This is the bounded-difference input of Steele's Efron–Stein bound Var(L_n) ≤ n for
words with independent letters; that bound, and the order of growth of the variance, are not
covered.
-/

namespace OMA.S_arxiv_1803_04052_c2

/-- X and Y have a common subsequence of length k. -/
def HasCommon {n a : ℕ} (X Y : Fin n → Fin a) (k : ℕ) : Prop :=
  ∃ i j : Fin k → Fin n, StrictMono i ∧ StrictMono j ∧ ∀ l, X (i l) = Y (j l)

/-- The length of a longest common subsequence of X and Y. -/
noncomputable def lcs {n a : ℕ} (X Y : Fin n → Fin a) : ℕ := by
  classical exact Nat.findGreatest (HasCommon X Y) n

theorem main :
    (∀ (n a : ℕ) (X Y : Fin n → Fin a), lcs X Y = lcs Y X) ∧
    (∀ (n a : ℕ) (X X' Y : Fin n → Fin a) (p : Fin n), (∀ q, q ≠ p → X q = X' q) →
      lcs X Y ≤ lcs X' Y + 1 ∧ lcs X' Y ≤ lcs X Y + 1) ∧
    (∀ (n a : ℕ) (X Y Y' : Fin n → Fin a) (p : Fin n), (∀ q, q ≠ p → Y q = Y' q) →
      lcs X Y ≤ lcs X Y' + 1 ∧ lcs X Y' ≤ lcs X Y + 1) := by
  sorry

end OMA.S_arxiv_1803_04052_c2
