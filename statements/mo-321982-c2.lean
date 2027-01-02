-- corrects: mo-321982
import Mathlib

/-!
Is there a normal separable sequential ℵ-space with uncountable extent?, https://mathoverflow.net/questions/321982
Credit: @pankajarm
Background result, not an answer: the Mrówka–Isbell space `Ψ(A)` named in the question, built here on
`ℕ ⊕ A` for an almost disjoint family `A` of infinite subsets of `ℕ`. Points of `ℕ` are isolated and a
neighbourhood of `a ∈ A` contains `a` and all but finitely many points of `a`. It is proved Hausdorff and
separable (`ℕ` is dense), and `A` is a closed discrete subspace, so the extent is at least `#A`.
Normality (which needs axioms such as MA + ¬CH), sequentiality and the ℵ-space property are not covered.
-/

namespace OMA.S_mo_321982_c2

/-- The topology of `Ψ(A)`: `U` is open iff every `a ∈ A` in `U` has all but finitely many of its points in `U`. -/
def psiTop (A : Set (Set ℕ)) : TopologicalSpace (ℕ ⊕ A) where
  IsOpen U := ∀ a : A, Sum.inr a ∈ U → {n | n ∈ a.1 ∧ Sum.inl n ∉ U}.Finite
  isOpen_univ := fun a _ => by simp
  isOpen_inter := fun U V hU hV a ha => by
    refine ((hU a ha.1).union (hV a ha.2)).subset ?_
    rintro n ⟨hn, hnUV⟩
    by_cases h : Sum.inl n ∈ U
    · exact Or.inr ⟨hn, fun h' => hnUV ⟨h, h'⟩⟩
    · exact Or.inl ⟨hn, h⟩
  isOpen_sUnion := fun S hS a ha => by
    obtain ⟨U, hUS, haU⟩ := ha
    refine (hS U hUS a haU).subset ?_
    rintro n ⟨hn, hnS⟩
    exact ⟨hn, fun h => hnS ⟨U, hUS, h⟩⟩

theorem main :
    ∀ A : Set (Set ℕ), (∀ a ∈ A, a.Infinite) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) →
      letI := psiTop A
      T2Space (ℕ ⊕ A) ∧ Dense (Set.range (Sum.inl : ℕ → ℕ ⊕ A)) ∧
        IsClosed (Set.range (Sum.inr : A → ℕ ⊕ A)) ∧
        DiscreteTopology (Set.range (Sum.inr : A → ℕ ⊕ A)) := by
  sorry

end OMA.S_mo_321982_c2
