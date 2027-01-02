import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1

-- Reduction neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H3.R1.H4.R1 of step neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H3.R1.H4
-- Credit: @Dyadd

/-!
The remaining large codes split by how much room their words have.

A thick model is a family of closed convex sets, in any dimension, whose patterns are all codewords
and in which every maximal word has a point interior to all of its sets. H1 bounds every code that
has a thick model and a missing intersection of maximal words. H2 bounds every code with a small
anchor certificate: seeds S that retain the critical maxima, prices for the free maxima, and a group
G of letters that may be enlarged together. H3 is the rest: no thick model and no such certificate.

H3 does not repeat the exclusions of union-safe and ordered codes and of codes missing only
singletons, since uniform or successive enlargement gives those codes a thick model.
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1

open OMA.S_neural_code_max_closed_dimension_grows
open scoped Classical

/-- Every code with a thick model and a missing intersection of maxima meets the bound. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (C : Set (Finset (Fin n))), ∅ ∈ C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), s.card < n ∧ s ∉ C ∧
      ∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) →
    (∃ d, RealizableIn C d) →
    (∃ (e : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin e))),
      (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧ (∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C) ∧
      ∀ M, Maximal (· ∈ C) M → ∃ x, ∀ i ∈ M, x ∈ interior (V i)) →
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

/-- Every code with a small anchor certificate meets the bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C → Finset.univ ∉ C → (∃ d, RealizableIn C d) →
    (∃ (S : Set (Finset (Fin n))) (m : ℕ) (Q B : Finset (Finset (Fin n))) (G : Finset (Fin n)),
      S ⊆ C ∧ 2 ≤ m ∧ Nat.card S ≤ m ∧ (∀ P ∈ B, P.Nonempty) ∧
      m + 1 + (Q.card + ∑ P ∈ B, (P.card-1)) < (n-1).choose ((n-1)/2) ∧
      (∀ M, Maximal (· ∈ C) M → (∃ t ⊆ M, t ∉ C) → M ∈ S ∨ ∃ t ⊆ M, t ∉ C ∧
        ∀ i ∈ M, i ∉ t → ∃ N, Maximal (· ∈ C) N ∧ M.erase i ⊆ N ∧ N ≠ M) ∧
      (∀ M, Maximal (· ∈ C) M → M ∉ S → (∀ t ⊆ M, t ∈ C) → M ∈ Q ∨ ∃ P ∈ B, M ⊂ P) ∧
      (∀ t, t ∉ C → (∃ a ∈ C, t ⊆ a) → (∀ x ∈ C, t \ G ⊆ x → ¬ x ⊆ t) ∨
        ∃ i ∈ t, i ∈ G ∧ ∀ x ∈ C, i ∈ x → ∃ j ∈ x, j ∈ G ∧ j ∉ t) ∧
      ∀ a ∈ C, (∃ t ⊆ a, t ∉ C) → a ∈ S ∨
        (∑ t with a ⊆ t ∧ ∃ b ∈ C, t ⊆ b, (-1 : ℤ)^t.card) ≠ 0 ∨
        ∃ M, Maximal (· ∈ C) M ∧ a ⊆ M ∧ ∀ x ∈ C, G ∩ M ⊆ x → x ⊆ M → x ∩ a ∈ C) →
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

/-- The remaining codes: no thick model and no anchor certificate. -/
def H3 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C →
    max n ((n-1).choose ((n-1)/2)) < Nat.card C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), 1 ≤ s.card ∧ s.card + 4 ≤ n ∧ s ∉ C ∧
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) ∧
      (∀ M, Maximal (· ∈ C) M → s ⊆ M → s.card + 2 ≤ M.card) ∧
      ∀ t ⊂ s, (∀ i ∉ t, ∃ M, Maximal (· ∈ C) M ∧ t ⊆ M ∧ i ∉ M) → t ∈ C) →
    (8 ≤ n → ∃ a ∈ C, n+1 < 3*a.card) → (∃ d, RealizableIn C d) →
    ¬ (∃ (e : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin e))),
      (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧ (∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C) ∧
      ∀ M, Maximal (· ∈ C) M → ∃ x, ∀ i ∈ M, x ∈ interior (V i)) →
    ¬ (∃ (S : Set (Finset (Fin n))) (m : ℕ) (Q B : Finset (Finset (Fin n))) (G : Finset (Fin n)),
      S ⊆ C ∧ 2 ≤ m ∧ Nat.card S ≤ m ∧ (∀ P ∈ B, P.Nonempty) ∧
      m + 1 + (Q.card + ∑ P ∈ B, (P.card-1)) < (n-1).choose ((n-1)/2) ∧
      (∀ M, Maximal (· ∈ C) M → (∃ t ⊆ M, t ∉ C) → M ∈ S ∨ ∃ t ⊆ M, t ∉ C ∧
        ∀ i ∈ M, i ∉ t → ∃ N, Maximal (· ∈ C) N ∧ M.erase i ⊆ N ∧ N ≠ M) ∧
      (∀ M, Maximal (· ∈ C) M → M ∉ S → (∀ t ⊆ M, t ∈ C) → M ∈ Q ∨ ∃ P ∈ B, M ⊂ P) ∧
      (∀ t, t ∉ C → (∃ a ∈ C, t ⊆ a) → (∀ x ∈ C, t \ G ⊆ x → ¬ x ⊆ t) ∨
        ∃ i ∈ t, i ∈ G ∧ ∀ x ∈ C, i ∈ x → ∃ j ∈ x, j ∈ G ∧ j ∉ t) ∧
      ∀ a ∈ C, (∃ t ⊆ a, t ∉ C) → a ∈ S ∨
        (∑ t with a ⊆ t ∧ ∃ b ∈ C, t ⊆ b, (-1 : ℤ)^t.card) ≠ 0 ∨
        ∃ M, Maximal (· ∈ C) M ∧ a ⊆ M ∧ ∀ x ∈ C, G ∩ M ⊆ x → x ⊆ M → x ∩ a ∈ C) →
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

theorem main : H1 → H2 → H3 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro thick anchor rest n hn C he dense nf witness large _ _ d U codes geo _
  have real : ∃ d, RealizableIn C d := ⟨d,U,codes,geo⟩
  suffices h : ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k by
    obtain ⟨k,lt,hk⟩ := h
    exact ⟨k,lt.trans_le (le_max_right _ _),hk⟩
  by_cases fat : (∃ (e : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin e))),
      (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧ (∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C) ∧
      ∀ M, Maximal (· ∈ C) M → ∃ x, ∀ i ∈ M, x ∈ interior (V i))
  · obtain ⟨s,_,small,miss,out,_⟩ := witness
    exact thick n hn C he nf ⟨s,by omega,miss,out⟩ real fat
  by_cases cert : (∃ (S : Set (Finset (Fin n))) (m : ℕ) (Q B : Finset (Finset (Fin n))) (G : Finset (Fin n)),
      S ⊆ C ∧ 2 ≤ m ∧ Nat.card S ≤ m ∧ (∀ P ∈ B, P.Nonempty) ∧
      m + 1 + (Q.card + ∑ P ∈ B, (P.card-1)) < (n-1).choose ((n-1)/2) ∧
      (∀ M, Maximal (· ∈ C) M → (∃ t ⊆ M, t ∉ C) → M ∈ S ∨ ∃ t ⊆ M, t ∉ C ∧
        ∀ i ∈ M, i ∉ t → ∃ N, Maximal (· ∈ C) N ∧ M.erase i ⊆ N ∧ N ≠ M) ∧
      (∀ M, Maximal (· ∈ C) M → M ∉ S → (∀ t ⊆ M, t ∈ C) → M ∈ Q ∨ ∃ P ∈ B, M ⊂ P) ∧
      (∀ t, t ∉ C → (∃ a ∈ C, t ⊆ a) → (∀ x ∈ C, t \ G ⊆ x → ¬ x ⊆ t) ∨
        ∃ i ∈ t, i ∈ G ∧ ∀ x ∈ C, i ∈ x → ∃ j ∈ x, j ∈ G ∧ j ∉ t) ∧
      ∀ a ∈ C, (∃ t ⊆ a, t ∉ C) → a ∈ S ∨
        (∑ t with a ⊆ t ∧ ∃ b ∈ C, t ⊆ b, (-1 : ℤ)^t.card) ≠ 0 ∨
        ∃ M, Maximal (· ∈ C) M ∧ a ⊆ M ∧ ∀ x ∈ C, G ∩ M ⊆ x → x ⊆ M → x ∩ a ∈ C)
  · exact anchor n C he nf real cert
  exact rest n hn C he dense nf witness large real fat cert

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1
