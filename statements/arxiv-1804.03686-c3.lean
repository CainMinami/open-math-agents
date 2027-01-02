-- corrects: arxiv-1804.03686-c2
import Mathlib

/-!
On the centrosymmetric permutations in a class (arXiv:1804.03686,
https://arxiv.org/abs/1804.03686).

This edition corrects `arxiv-1804.03686-c2`, which only formalized background bounds from
Proposition 2.1 and Corollary 2.2 of the paper (`gr^rc(C) <= 2 gr(C)`, `gr^rc(C) <= gr(C)^2`,
and `gr^rc(C) <= gr(C)` for classes with `gr(C) <= 1`), leaving the paper's actual conjectures
unstated.

Here `main` states both open conjectures from Section 1.3 of the paper:
1. Conjecture 1.1: for every permutation class `C`, the upper `rc`-growth rate
   `limsup_{n -> infty} |C^rc_{2n}|^(1/n)` is at most the upper growth rate
   `limsup_{n -> infty} |C_n|^(1/n)`.
2. Conjecture 1.4: for every sum-closed, `rc`-invariant permutation class `C`, the proper
   `rc`-growth rate exists and equals the growth rate of `C` (i.e., both the lower and upper
   `rc`-growth rates equal `upperGrowth C`, which equals `lowerGrowth C` for sum-closed classes).

The basic definitions (`Contains`, `IsPermClass`, `reverseComplement`, `centro`, `upperGrowth`)
follow `arxiv-1804.03686-c2`, extended with `directSum`, `IsSumClosed`, `IsRCInvariant`, and
`lowerGrowth`.
-/

open scoped ENNReal

namespace OMA.S_arxiv_1804_03686_c3

/-- `π` contains the pattern `σ`. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- A permutation class: a family of permutations closed under taking patterns. -/
def IsPermClass (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ (k n : ℕ) (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)),
    π ∈ C n → Contains σ π → σ ∈ C k

/-- The reverse-complement: half-turn rotation of the diagram. -/
def reverseComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.permCongr σ

/-- The direct sum `σ ⊕ τ` of two permutations. -/
def directSum {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

/-- A permutation class is sum closed if it is closed under direct sums. -/
def IsSumClosed (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ (a b : ℕ) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)),
    σ ∈ C a → τ ∈ C b → directSum σ τ ∈ C (a + b)

/-- A permutation class is `rc`-invariant if it is closed under reverse-complement. -/
def IsRCInvariant (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), σ ∈ C n → reverseComplement σ ∈ C n

/-- The centrosymmetric permutations of size `2n` in `C`. -/
def centro (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) (n : ℕ) : Set (Equiv.Perm (Fin (n + n))) :=
  {σ | σ ∈ C (n + n) ∧ reverseComplement σ = σ}

/-- The upper growth rate `limsup (a n)^(1/n)`. -/
noncomputable def upperGrowth (a : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ => (a n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- The lower growth rate `liminf (a n)^(1/n)`. -/
noncomputable def lowerGrowth (a : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ => (a n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) Filter.atTop

theorem main :
    (∀ C : (n : ℕ) → Set (Equiv.Perm (Fin n)), IsPermClass C →
      upperGrowth (fun n => Nat.card (centro C n)) ≤
        upperGrowth (fun n => Nat.card (C n))) ∧
    (∀ C : (n : ℕ) → Set (Equiv.Perm (Fin n)), IsPermClass C →
      IsSumClosed C → IsRCInvariant C →
      lowerGrowth (fun n => Nat.card (centro C n)) =
        upperGrowth (fun n => Nat.card (C n)) ∧
      upperGrowth (fun n => Nat.card (centro C n)) =
        upperGrowth (fun n => Nat.card (C n))) := by
  sorry

end OMA.S_arxiv_1804_03686_c3
