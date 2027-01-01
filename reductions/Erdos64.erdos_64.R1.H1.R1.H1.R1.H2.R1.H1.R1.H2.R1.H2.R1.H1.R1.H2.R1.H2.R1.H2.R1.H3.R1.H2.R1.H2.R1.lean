import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Split of the open prism branch H3.R1.H2.R1.H2 by whether some generator has order at least 15 in the abelianization while the other generator has nontrivial image there. The H1 branch is an infinite structural family closed uniformly in the abelianization via the Fin 5 × Fin 3 Theta(8) and four universal Z-embedding Theta(8)/Dumbbell(8) patterns. -/

-- PROVENANCE by Marcellus
-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- H1: the H3.R1.H2.R1.H2 hypotheses, and ((15 ≤ orderOf ā ∧ b̄ ≠ 1) ∨ (15 ≤ orderOf b̄ ∧ ā ≠ 1)) in Q ⧸ commutator Q.
-- H2: the H3.R1.H2.R1.H2 hypotheses, and the negation of that condition.

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((5 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (5 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = QuotientGroup.mk' (commutator Q) a ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹) ∧
      7 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
    ¬ (orderOf a = 3 ∧ orderOf b = 3 ∧
      Commute (a * b * a⁻¹ * b⁻¹) a ∧ Commute (a * b * a⁻¹ * b⁻¹) b) →
    (Nat.card Q ≠ 21) →
    ((15 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ≠ 1) ∨
     (15 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ≠ 1)) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

def H2 : Prop :=
∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((5 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (5 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = QuotientGroup.mk' (commutator Q) a ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹) ∧
      7 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
    ¬ (orderOf a = 3 ∧ orderOf b = 3 ∧
      Commute (a * b * a⁻¹ * b⁻¹) a ∧ Commute (a * b * a⁻¹ * b⁻¹) b) →
    (Nat.card Q ≠ 21) →
    ¬ ((15 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ≠ 1) ∨
     (15 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ≠ 1)) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 Q _ _ a b hgen hodd hnc hmet hmon hnot1 hnot2 hnot3 hne21
  by_cases hc :
      (15 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
        QuotientGroup.mk' (commutator Q) b ≠ 1) ∨
      (15 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
        QuotientGroup.mk' (commutator Q) a ≠ 1)
  · exact h1 Q a b hgen hodd hnc hmet hmon hnot1 hnot2 hnot3 hne21 hc
  · exact h2 Q a b hgen hodd hnc hmet hmon hnot1 hnot2 hnot3 hne21 hc

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
