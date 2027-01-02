-- corrects: arxiv-2212.08797
import Mathlib

/-!
Wu and Chang, Algorithm 5, https://arxiv.org/abs/2212.08797.
A uniform permutation restricted to its first s positions gives simple random
sampling without replacement. The selector sees only these s rows. Each column
maximizes squared normalized residual independently. For consistent systems
this minimizes total squared error among all sampled assignments, pointwise
and hence also in expectation (the last inequality sums over equally likely
permutations, comparing with a uniform single shared row).
-/
namespace OMA.S_arxiv_2212_08797_c2
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def score (a : E) (b : ℝ) (x : E) : ℝ :=
  (b - ⟪a, x⟫) ^ 2 / ‖a‖ ^ 2

noncomputable def step (a : E) (b : ℝ) (x : E) : E :=
  x + ((b - ⟪a, x⟫) / ‖a‖ ^ 2) • a

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m s k : ℕ) (hs : 0 < s) (h : s < m) (hk : 2 ≤ k),
    ∃ pick : (Fin s → E) → (Fin s → Fin k → ℝ) → (Fin k → E) → Fin k → Fin s,
    ∀ (A : Fin m → E) (B : Fin m → Fin k → ℝ) (X : Fin k → E),
    (∀ i, A i ≠ 0) →
    let row := fun (p : Equiv.Perm (Fin m)) (i : Fin s) => p (Fin.castLE h.le i)
    let chosen := fun p => pick (A ∘ row p) (B ∘ row p) X
    (∀ p j i, score (A (row p i)) (B (row p i) j) (X j) ≤
      score (A (row p (chosen p j))) (B (row p (chosen p j)) j) (X j)) ∧
    ∀ Y : Fin k → E, (∀ i j, ⟪A i, Y j⟫ = B i j) →
    let loss := fun p (f : Fin k → Fin s) =>
      ∑ j, ‖step (A (row p (f j))) (B (row p (f j)) j) (X j) - Y j‖ ^ 2
    (∀ p f, loss p (chosen p) ≤ loss p f) ∧
    (∑ p, loss p (chosen p)) ≤ ∑ p, loss p (fun _ => ⟨0, hs⟩) := by
  sorry

end OMA.S_arxiv_2212_08797_c2
