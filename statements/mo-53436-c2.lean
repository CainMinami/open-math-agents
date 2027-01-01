-- corrects: mo-53436
import Mathlib

/-!
Igor Rivin, Asymptotic rearrangement, https://mathoverflow.net/q/53436.

Both sets are first listed in increasing order, then σ gives the new order
of the second. We answer the order of growth alternative for distinct sums.
Linear overlap of the two rank prefixes is necessary for every permutation.
It is also sufficient when the number of inversions inside the rank square
is O(n). Both tests use only ranks. For example, swapping every adjacent
pair satisfies both tests without fixing any index.
-/
namespace OMA.S_mo_53436_c2
open Filter
open scoped Topology

def square (σ : Equiv.Perm ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => σ i < n

def inversions (σ : Equiv.Perm ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ square σ n, ((square σ n).filter fun j => i < j ∧ σ j < σ i).card

def linearOverlap (σ : Equiv.Perm ℕ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d * n ≤ ((square σ n).card : ℝ)

noncomputable def sumCount (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (L : ℝ) : ℕ := by
  classical
  exact (((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).image
    (fun i => a i + b (σ i))).card

def sameOrder (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (α : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    c * L ^ α ≤ (sumCount a b σ A L : ℝ) ∧ (sumCount a b σ A L : ℝ) ≤ C * L ^ α

theorem main : ∀ (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ) (α : ℝ),
    0 < α → StrictMono a → StrictMono b → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ L i, a i < L ↔ i < A L) → (∀ L i, b i < L ↔ i < B L) →
    Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1) →
    Tendsto (fun L => (B L : ℝ) / L ^ α) atTop (𝓝 1) →
    (sameOrder a b σ A α → linearOverlap σ) ∧
    ((∃ K : ℕ, ∀ᶠ n : ℕ in atTop, inversions σ n ≤ K * n) →
      (sameOrder a b σ A α ↔ linearOverlap σ)) := by sorry

end OMA.S_mo_53436_c2
