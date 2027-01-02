import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1

/- Partition by support counts or by disjoint intervals of the maximum score. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
     ((s = 3 ∧ k = 15)) →
     0 ≤ v A → v A < (([2640,2820,3090,3135,3165,3360,3440,3480,3510,3600,3640,3660,3675,3750,3755,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum → False)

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
     ((s = 3 ∧ k = 15)) →
     (([2640,2820,3090,3135,3165,3360,3440,3480,3510,3600,3640,3660,3675,3750,3755,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum ≤ v A → v A < (([2865,3010,3015,3440,3440,3500,3600,3660,3675,3720,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum → False)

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
     ((s = 3 ∧ k = 15)) →
     (([2865,3010,3015,3440,3440,3500,3600,3660,3675,3720,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum ≤ v A → v A < (([2795,2830,3095,3480,3500,3600,3640,3670,3675,3740,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum → False)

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
     ((s = 3 ∧ k = 15)) →
     (([2795,2830,3095,3480,3500,3600,3640,3670,3675,3740,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum ≤ v A → v A < (([2760,2790,2995,3095,3480,3500,3510,3600,3640,3660,3670,3740,3755,3780,3795,3825,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum → False)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 G A s k tri free _ _ good best d bot top
  let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
  rcases lt_or_ge (v A) (([2640,2820,3090,3135,3165,3360,3440,3480,3510,3600,3640,3660,3675,3750,3755,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum with lt|lb1
  · exact h1 G A s k tri free good best d bot lt
  rcases lt_or_ge (v A) (([2865,3010,3015,3440,3440,3500,3600,3660,3675,3720,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum with lt|lb2
  · exact h2 G A s k tri free good best d lb1 lt
  rcases lt_or_ge (v A) (([2795,2830,3095,3480,3500,3600,3640,3670,3675,3740,3750,3755,3780,3790,3795,4460,4470,4475] : List Nat).map fun n => (2 : Nat)^n).sum with lt|lb3
  · exact h3 G A s k tri free good best d lb2 lt
  exact h4 G A s k tri free good best d lb3 top

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
