-- corrects: arxiv-2306.10387
import Mathlib

/-!
# Every finite poset has bounded external saturation number

Source: Dömötör Pálvölgyi and Balázs Patkós, *Projective and external saturation problem for
posets*, https://arxiv.org/abs/2306.10387v1, Section 1.2, Definition 1.8 and Conjecture 1.9.

Quote (abstract): "We conjecture that all finite posets have bounded external saturation number".
Conjecture 1.9 says that the number for `P` and `n` is at most a constant `C_P` independent of `n`.

**What was wrong.** The previous version gave an exact value for antichains, for all `n`. It is
false for small `n`, where the whole Boolean lattice contains no large antichain, and it is not
the conjecture.

**What changed.** `main` is now Conjecture 1.9 for all finite posets.

Notes.
* A family `F` of subsets of `[N]` is external `P`-saturated for `B_n`, where `n ≤ N`, if there is a
  set `A` disjoint from `[n]` such that `F` contains no copy of `P`, adding any missing set `A ∪ B`
  with `B ⊆ [n]` creates a copy of `P`, and different members of `F` have different traces on `[n]`.
* Copies are strong copies: an order embedding of `P` into the family (Section 1.1).
* The external saturation number is the smallest size of such a family over all `N` and `A`. That it
  is at most `C` means that one family has at most `C` members.
* `P` is nonempty. No family avoids the empty poset.
-/

namespace OMA.S_arxiv_2306_10387_c2

/-- The set `[n]` inside `[N]`. -/
def base (n N : ℕ) : Finset (Fin N) := Finset.univ.filter fun x => x.val < n

/-- The family `F` contains a strong copy of `P`. -/
def ContainsCopy (P : Type) [PartialOrder P] {N : ℕ} (F : Finset (Finset (Fin N))) : Prop :=
  ∃ f : P ↪o Finset (Fin N), ∀ x : P, f x ∈ F

/-- External `P`-saturated families for `B_n` (Definition 1.8). -/
def IsExternalSaturated (P : Type) [PartialOrder P] (n : ℕ) {N : ℕ}
    (F : Finset (Finset (Fin N))) : Prop :=
  ∃ A : Finset (Fin N), Disjoint A (base n N) ∧ ¬ ContainsCopy P F ∧
    (∀ B : Finset (Fin N), B ⊆ base n N → A ∪ B ∉ F → ContainsCopy P (insert (A ∪ B) F)) ∧
    ∀ X ∈ F, ∀ Y ∈ F, X ∩ base n N = Y ∩ base n N → X = Y

/-- Conjecture 1.9 of arXiv:2306.10387. -/
theorem main :
    ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], ∃ C : ℕ, ∀ n : ℕ,
      ∃ N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
        IsExternalSaturated P n F ∧ F.card ≤ C := by
  sorry

end OMA.S_arxiv_2306_10387_c2
