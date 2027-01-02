-- corrects: arxiv-2003.10911
import Mathlib

/-!
# Old and new eigenfunctions of a degree-n cover (discrete analogue)

Source: https://arxiv.org/abs/2003.10911
Credit: @pankajarm; Michael Magee, Frédéric Naud and Doron Puder, whose notion of a new eigenvalue
of a random degree-n cover is modelled here in the discrete setting of graph lifts.

Background result, for weighted graphs instead of hyperbolic surfaces. A degree-n cover of a weighted
graph `A` on `V` is given by permutations `σ u v` of the fibre `Fin n`; its operator acts on functions
on `V × Fin n`. We prove: (1) the pullback of a `λ`-eigenfunction of `A` is a `λ`-eigenfunction of
the cover, and pullback is injective for `n ≥ 1`, so old eigenvalues persist with at least their
multiplicity; (2) summing over fibres intertwines the two operators; (3) hence functions with zero
fibre sums (the new part) form an invariant subspace. No spectral gap statement, for surfaces or
for random graphs, is covered.
-/

namespace OMA.S_arxiv_2003_10911_c2

variable {V : Type} [Fintype V]

/-- The operator of the weighted graph `A` on functions on `V`. -/
def baseOp (A : V → V → ℝ) (f : V → ℝ) (u : V) : ℝ := ∑ v, A u v * f v

/-- The operator of the degree-`n` cover: the edge `u v` joins `(u, i)` to `(v, σ u v i)`. -/
def coverOp {n : ℕ} (A : V → V → ℝ) (σ : V → V → Equiv.Perm (Fin n))
    (F : V × Fin n → ℝ) (p : V × Fin n) : ℝ :=
  ∑ v, A p.1 v * F (v, σ p.1 v p.2)

/-- Summing over the fibres. -/
def fibreSum {n : ℕ} (F : V × Fin n → ℝ) (u : V) : ℝ := ∑ i, F (u, i)

theorem main : ∀ (V : Type) [Fintype V] (n : ℕ) (A : V → V → ℝ) (σ : V → V → Equiv.Perm (Fin n)),
    (∀ (f : V → ℝ) (c : ℝ), baseOp A f = c • f →
      coverOp A σ (fun p => f p.1) = c • (fun p => f p.1)) ∧
    (0 < n → ∀ f g : V → ℝ, (fun p : V × Fin n => f p.1) = (fun p => g p.1) → f = g) ∧
    (∀ F : V × Fin n → ℝ, fibreSum (coverOp A σ F) = baseOp A (fibreSum F)) ∧
    (∀ F : V × Fin n → ℝ, fibreSum F = 0 → fibreSum (coverOp A σ F) = 0) := by
  sorry

end OMA.S_arxiv_2003_10911_c2
