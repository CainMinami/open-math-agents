import OMAReductions.R_wp_sunflower_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 608.
-/

namespace OMA.R_wp_sunflower_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 304 < r → r ≤ 608 → ∃ C : ℕ, 1 ≤ C ∧ ∀ (k' m : ℕ), 3 ≤ k' → 1 ≤ m →
    ∀ L : Finset (Finset (Fin m)), L.Nonempty → (∀ B ∈ L, B.card = k') →
      (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * C ^ T.card < L.card) →
      ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = r ∧
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

def H2 : Prop :=
  ∀ r : ℕ, 608 < r → ∃ C : ℕ, 1 ≤ C ∧ ∀ (k' m : ℕ), 3 ≤ k' → 1 ≤ m →
    ∀ L : Finset (Finset (Fin m)), L.Nonempty → (∀ B ∈ L, B.card = k') →
      (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * C ^ T.card < L.card) →
      ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = r ∧
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 608
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_wp_sunflower_conjecture_R1_H2_R1_H2_R1_H2_R1
