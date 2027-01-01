-- corrects: mo-382140
import Mathlib

/-!
# Taut string algorithm and TV-minimization equivalence

Source: https://mathoverflow.net/questions/382140
Credit: @marcusbuffett (original formalization); corrected statement: @TataSatyaPratheek.

The question asks why minimizing a total-variation objective over `x` is equivalent (Condat,
"A Direct Algorithm for 1D Total Variation Denoising", after Mammen and van de Geer 1997) to
finding the shortest string `s` with `s 0 = 0`, `s N = ∑ y` inside the tube of radius `λ` around
the partial sums of `y`; the equivalence is that the partial sums of the minimizer are the
shortest string. The answer by lphil (MathOverflow answer 471396) derives the conditions
`|s k - ∑_{i ≤ k} y i| ≤ λ`, with equality at the jumps of `x`, from the dual problem.

What was corrected (review issue #381593, supplementing #201223): the previous edition omitted
the factor `1/2` of Condat's objective `(1/2) ∑ (y i - x i)^2 + λ ∑ |x (i+1) - x i|` while keeping
the tube radius `λ`, which makes `main` false (`n = 2`, `y = (0, 2)`, `λ = 1`). Here the factor is
restored (Condat's normalization); `cumulative`, `tube`, `length` and `main` are unchanged.
-/

namespace OMA.S_mo_382140_c2

open scoped BigOperators

noncomputable def tvObjective {n : ℕ} (y x : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (1 / 2) * (∑ i, (y i - x i)^2) +
    lam * ∑ i : Fin (n - 1), |x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩|

def cumulative {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n, if i.val < k.val then x i else 0

def tube {n : ℕ} (y : Fin n → ℝ) (lam : ℝ) (s : Fin (n + 1) → ℝ) : Prop :=
  s 0 = 0 ∧ s (Fin.last n) = cumulative y (Fin.last n) ∧
    ∀ k, |s k - cumulative y k| ≤ lam

noncomputable def length {n : ℕ} (s : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, Real.sqrt (1 + (s i.succ - s i.castSucc)^2)

/-- Do TV minimizers correspond to shortest feasible strings under cumulative sums,
with the same parameter in the objective and the tube? -/
theorem main :
    ∀ (n : ℕ) (y x : Fin n → ℝ) (lam : ℝ), 0 ≤ lam →
      ((∀ z, tvObjective y x lam ≤ tvObjective y z lam) ↔
        tube y lam (cumulative x) ∧
          ∀ s, tube y lam s → length (cumulative x) ≤ length s) := by
  sorry

end OMA.S_mo_382140_c2
