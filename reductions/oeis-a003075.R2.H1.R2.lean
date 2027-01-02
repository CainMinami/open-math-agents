import OMAReductions.R_oeis_a003075_R2
import Mathlib

open OMA.S_oeis_a003075

namespace OMA.R_oeis_a003075_R2_H1_R2

/-- The zero-one principle, including networks of arbitrary length. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : List (Fin n × Fin n)),
    (∀ x : Fin n → Fin 2, Monotone (run L (fun i => (x i).val))) →
    ∀ v : Fin n → ℕ, Monotone (run L v)

/-- Existence of a valid network sorting the Boolean cube ensures
the infimum is taken over a nonempty set. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ L : List (Fin n × Fin n), (∀ c ∈ L, c.1 < c.2) ∧
    ∀ x : Fin n → Fin 2, Monotone (run L (fun i => (x i).val))

/-- A layer k consists of input sets requiring at least k comparators.
To certify a transition it suffices to exhibit a subset of the image.
This permits keeping just inclusion-minimal sets in each layer. -/
def H3 : Prop :=
  ∀ (n b : ℕ) (A : Fin (b+1) → Set (Set (Fin n → Fin 2))),
    (∀ (k : ℕ) (hk : k < b), ∀ S ∈ A ⟨k+1, by omega⟩,
      (∃ x ∈ S, ¬ Monotone (fun i => (x i).val)) ∧
      ∀ c : Fin n × Fin n, c.1 < c.2 → ∃ T ∈ A ⟨k,by omega⟩,
        ∀ y ∈ T, ∃ x ∈ S, (fun i => (y i).val) = comparator c (fun i => (x i).val)) →
    ∀ (k : ℕ) (hk : k ≤ b) (S : Set (Fin n → Fin 2)), S ∈ A ⟨k,by omega⟩ →
      ∀ L : List (Fin n × Fin n), (∀ c ∈ L, c.1 < c.2) →
      (∀ x ∈ S, Monotone (run L (fun i => (x i).val))) → k ≤ L.length

/-- Finite local certificates on the Boolean cubes. Only a single
input set at the top layer is needed. No quantification over networks. -/
def H4 : Prop :=
  ∀ n b : ℕ, (n,b) ∈ ([(13,45),(14,51),(15,56),(16,60)] : List (ℕ × ℕ)) →
    ∃ A : Fin (b+1) → Set (Set (Fin n → Fin 2)), (A (Fin.last b)).Nonempty ∧
      ∀ (k : ℕ) (hk : k < b), ∀ S ∈ A ⟨k+1, by omega⟩,
      (∃ x ∈ S, ¬ Monotone (fun i => (x i).val)) ∧
      ∀ c : Fin n × Fin n, c.1 < c.2 → ∃ T ∈ A ⟨k,by omega⟩,
        ∀ y ∈ T, ∃ x ∈ S, (fun i => (y i).val) = comparator c (fun i => (x i).val)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003075_R2.H1 := by
  intro binary existsNet lower cert
  have bound (n b : ℕ) (h : (n,b) ∈ ([(13,45),(14,51),(15,56),(16,60)] : List (ℕ × ℕ))) :
      b ≤ minSize n := by
    obtain ⟨L,hl,hs⟩ := existsNet n
    obtain ⟨A,⟨S,hS⟩,ha⟩ := cert n b h
    unfold minSize
    apply le_csInf
    · exact ⟨L.length,L,⟨hl,binary n L hs⟩,rfl⟩
    · rintro _ ⟨K,hK,rfl⟩
      exact lower n b A ha b le_rfl S hS K hK.1 (fun _ _ => hK.2 _)
  exact ⟨bound _ _ (by decide), bound _ _ (by decide),
    bound _ _ (by decide), bound _ _ (by decide)⟩

end OMA.R_oeis_a003075_R2_H1_R2

