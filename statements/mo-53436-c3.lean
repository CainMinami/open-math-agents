-- corrects: mo-53436-c2
import Mathlib

/-!
Asymptotic rearrangement, https://mathoverflow.net/q/53436.

The count here is of indices, including one index for each occurrence of a
repeated sum, as in the group-action motivation. The rank-prefix comparison
from mo-53436-c2 gives an equivalence for this count without an inversion
bound. For an exact leading constant, count points of the permutation in the
first n ranks below the power curve specified by the exponent. Convergence of
this count divided by n is equivalent to convergence of the original
normalized count, with the same constant. The rank test uses neither of the
two input sequences.
-/
namespace OMA.S_mo_53436_c3

open Filter
open scoped Topology

def square (σ : Equiv.Perm ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => σ i < n

def linearOverlap (σ : Equiv.Perm ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d * n ≤ ((square σ n).card : ℝ)

noncomputable def hits (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ)
    (L : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (A L)).filter fun i => a i + b (σ i) < L

def sameOrder (F : ℝ → ℕ) (α : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ L : ℝ in atTop, c * L ^ α ≤ (F L : ℝ) ∧ (F L : ℝ) ≤ C * L ^ α

noncomputable def rank (α : ℝ) (i : ℕ) : ℝ := (i : ℝ) ^ α⁻¹

noncomputable def rankCount (σ : Equiv.Perm ℕ) (α : ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter
    (fun i => rank α i + rank α (σ i) < rank α n)).card

theorem main : ∀ (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ) (α : ℝ)
    (hα : 0 < α) (ha : StrictMono a) (hb : StrictMono b)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (ca : ∀ L i, a i < L ↔ i < A L) (cb : ∀ L i, b i < L ↔ i < B L)
    (asymA : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1))
    (asymB : Tendsto (fun L => (B L : ℝ) / L ^ α) atTop (𝓝 1)),
    (sameOrder (fun L => (hits a b σ A L).card) α ↔ linearOverlap σ) ∧
    ∀ C : ℝ, 0 < C →
      (Tendsto (fun L => ((hits a b σ A L).card : ℝ) / L ^ α) atTop (𝓝 C) ↔
        Tendsto (fun n : ℕ => (rankCount σ α n : ℝ) / n) atTop (𝓝 C)) := by
  sorry

end OMA.S_mo_53436_c3
