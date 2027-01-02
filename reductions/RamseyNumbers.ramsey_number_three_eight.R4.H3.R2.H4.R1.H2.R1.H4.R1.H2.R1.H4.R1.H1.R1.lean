import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1

/- Partition by support counts or by disjoint intervals of the maximum score. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 3 ∧ k = 15) ∨ (s = 3 ∧ k = 16) ∨ (s = 4 ∧ k = 14)) →
     0 ≤ v A → False)

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 4 ∧ k = 15)) →
     0 ≤ v A → False)

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 4 ∧ k = 16)) →
     0 ≤ v A → False)

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 5 ∧ k = 13)) →
     0 ≤ v A → False)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 G A s k tri free _ _ good best d bot
  rcases d with h|h|h|h|h|h
  · exact h1 G A s k tri free good best (Or.inl h) bot
  · exact h1 G A s k tri free good best (Or.inr (Or.inl h)) bot
  · exact h1 G A s k tri free good best (Or.inr (Or.inr h)) bot
  · exact h2 G A s k tri free good best h bot
  · exact h3 G A s k tri free good best h bot
  · exact h4 G A s k tri free good best h bot

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
