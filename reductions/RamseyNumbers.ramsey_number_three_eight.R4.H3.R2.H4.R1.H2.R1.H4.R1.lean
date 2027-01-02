import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1

/- Seven singleton rows and four large rows form a separate boundary case. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) →
    7 ≤ (univ.filter fun i => (A i).card = 1).card → (univ.filter fun i => (A i).card = 1).card ≤ 7 →
    16 ≤ (univ.filter fun i => (A i).card ≤ 2).card → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) → (univ.filter fun i => (A i).card = 2).card ≤ 14 → 3 ≤ (univ.filter fun i => (A i).card = 1).card → (univ.filter fun i => (A i).card = 1).card ≤ 7 →
    18 ≤ 2 * (univ.filter fun i => (A i).card = 1).card + (univ.filter fun i => (A i).card = 2).card →
    (univ.filter fun i => (A i).card ≤ 2).card ≤ 16 →
    (∀ (i : Fin 20) (y : Fin 7), A i = {y} → ∀ j, i ≠ j →
      (∀ z ∈ A j, z ≠ y → ∃ k, k ≠ j ∧ A k = {y,z}) → F.Adj i j) →
    ((univ.filter fun i => (A i).card = 1).card = 7 → (univ.filter fun i => (A i).card ≤ 2).card ≤ 15) → False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1.H4 := by
  intro top rest F A tri free pos one apart cap deg edges hall total p s b low bound star
  apply rest F A tri free pos one apart cap deg edges hall total p s b low bound star
  intro eq
  by_contra! more
  exact top F A tri free pos one apart cap deg edges hall total eq.ge b (by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1
