-- corrects: arxiv-2607.18206
import Mathlib

/-!
Maximal k-wise intersecting families (Erdős–Kleitman), https://arxiv.org/abs/2607.18206
Credit: @pankajarm
Background result on the objects of the question, for every k ≥ 2 and n: a maximal k-wise
intersecting family F of subsets of [n] is an up-set (closed under taking supersets) and has at
most 2^(n-1) members (2 |F| ≤ 2^n), and for n ≥ 1 the star {A : 0 ∈ A} is a maximal k-wise
intersecting family with exactly 2^(n-1) members. The minimum size of a maximal k-wise intersecting
family, which the question asks for, is not covered.
Subsets of [n] are Finsets of Fin n; k-wise intersecting means every nonempty subfamily of at most
k members has nonempty intersection (S.inf id).
-/

namespace OMA.S_arxiv_2607_18206_c2

/-- Every nonempty subfamily of at most `k` members has a common element. -/
def KInter {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ S ⊆ F, S.Nonempty → S.card ≤ k → (S.inf id).Nonempty

/-- `F` is k-wise intersecting and no other subset of [n] can be added. -/
def MaxKInter {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  KInter k F ∧ ∀ B, B ∉ F → ¬ KInter k (insert B F)

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
    (∀ F : Finset (Finset (Fin n)), MaxKInter k F →
      (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) ∧ 2 * F.card ≤ 2 ^ n) ∧
    (∀ h : 0 < n, MaxKInter k (Finset.univ.filter fun A : Finset (Fin n) => ⟨0, h⟩ ∈ A) ∧
      (Finset.univ.filter fun A : Finset (Fin n) => ⟨0, h⟩ ∈ A).card = 2 ^ (n - 1)) := by
  sorry

end OMA.S_arxiv_2607_18206_c2
