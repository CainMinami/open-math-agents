import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1

/- Split the maximum-score representatives by the sum of their small masks. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private theorem pick {α : Type} [Fintype α] (P : α → Prop) (f : α → Nat)
    (a : α) (ha : P a) : ∃ b, P b ∧ ∀ c, P c → f c ≤ f b := by
  obtain ⟨b,hb,mb⟩ := exists_max_image (univ.filter P) f ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => mb _ (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∀ i, 1 ≤ (A i).card) →
    (univ.filter fun i => (A i).card ≤ 1).card = 6 →
    (univ.filter fun i => (A i).card ≤ 2).card = 16 →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∑ i, (A i).card ≤ 42) →
    (let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     ∀ B : Fin 20 → Finset (Fin 7), (∀ i j, G.Adj i j → Disjoint (B i) (B j)) →
       (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) →
       (∀ i, 1 ≤ (B i).card) →
       (univ.filter fun i => (B i).card ≤ 1).card = 6 →
       (univ.filter fun i => (B i).card ≤ 2).card = 16 →
       (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) →
       (∑ i, (B i).card ≤ 42) → v B ≤ v A) →
    0 ≤ (∑ i ∈ univ.filter (fun i => (A i).card ≤ 2), ∑ z ∈ A i, (2 : Nat) ^ z.val) → (∑ i ∈ univ.filter (fun i => (A i).card ≤ 2), ∑ z ∈ A i, (2 : Nat) ^ z.val) ≤ 460 → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∀ i, 1 ≤ (A i).card) →
    (univ.filter fun i => (A i).card ≤ 1).card = 6 →
    (univ.filter fun i => (A i).card ≤ 2).card = 16 →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∑ i, (A i).card ≤ 42) →
    (let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     ∀ B : Fin 20 → Finset (Fin 7), (∀ i j, G.Adj i j → Disjoint (B i) (B j)) →
       (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) →
       (∀ i, 1 ≤ (B i).card) →
       (univ.filter fun i => (B i).card ≤ 1).card = 6 →
       (univ.filter fun i => (B i).card ≤ 2).card = 16 →
       (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) →
       (∑ i, (B i).card ≤ 42) → v B ≤ v A) →
    461 ≤ (∑ i ∈ univ.filter (fun i => (A i).card ≤ 2), ∑ z ∈ A i, (2 : Nat) ^ z.val) → (∑ i ∈ univ.filter (fun i => (A i).card ≤ 2), ∑ z ∈ A i, (2 : Nat) ^ z.val) ≤ 468 → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (∀ i j, G.Adj i j → Disjoint (A i) (A j)) →
    (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∀ i, 1 ≤ (A i).card) →
    (univ.filter fun i => (A i).card ≤ 1).card = 6 →
    (univ.filter fun i => (A i).card ≤ 2).card = 16 →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∑ i, (A i).card ≤ 42) →
    (let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     ∀ B : Fin 20 → Finset (Fin 7), (∀ i j, G.Adj i j → Disjoint (B i) (B j)) →
       (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) →
       (∀ i, 1 ≤ (B i).card) →
       (univ.filter fun i => (B i).card ≤ 1).card = 6 →
       (univ.filter fun i => (B i).card ≤ 2).card = 16 →
       (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) →
       (∑ i, (B i).card ≤ 42) → v B ≤ v A) →
    469 ≤ (∑ i ∈ univ.filter (fun i => (A i).card ≤ 2), ∑ z ∈ A i, (2 : Nat) ^ z.val) → False

def H4 : Prop :=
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
    ((univ.filter fun i => (A i).card = 1).card = 7 → (univ.filter fun i => (A i).card ≤ 2).card ≤ 15) →
    ((univ.filter fun i => (A i).card = 1).card = 6 → (univ.filter fun i => (A i).card ≤ 2).card ≤ 15) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1.H2 := by
  intro a b c rest G A tri free pos one apart cap deg edges hall total p s top low bound star seven
  apply rest G A tri free pos one apart cap deg edges hall total p s top low bound star seven
  intro six
  by_contra! more
  have one' : (univ.filter fun i => (A i).card ≤ 1).card = 6 := by
    rw [← six]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    have := pos i
    omega
  let P (B : Fin 20 → Finset (Fin 7)) : Prop :=
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = 6 ∧
      (univ.filter fun i => (B i).card ≤ 2).card = 16 ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
  let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
  have h : P A := ⟨apart,hall,pos,one',by omega,cap,total⟩
  obtain ⟨B,mem,best⟩ := pick P v A h
  obtain ⟨ap,ha,po,si,kt,ca,to'⟩ := mem
  have opt : ∀ C : Fin 20 → Finset (Fin 7), (∀ i j, G.Adj i j → Disjoint (C i) (C j)) →
       (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion C).card) →
       (∀ i, 1 ≤ (C i).card) →
       (univ.filter fun i => (C i).card ≤ 1).card = 6 →
       (univ.filter fun i => (C i).card ≤ 2).card = 16 →
       (∀ y, (univ.filter fun i => y ∈ C i).card ≤ 6) →
       (∑ i, (C i).card ≤ 42) → v C ≤ v B := by
    intro C h1 h2 h3 h4 h5 h6 h7
    exact best C ⟨h1,h2,h3,h4,h5,h6,h7⟩
  let w : Nat := (∑ i ∈ univ.filter (fun i => (B i).card ≤ 2), ∑ z ∈ B i, (2 : Nat) ^ z.val)
  by_cases h1 : w ≤ 460
  · exact a G B tri free ap ha po si kt ca to' opt (Nat.zero_le _) h1
  by_cases h2 : w ≤ 468
  · exact b G B tri free ap ha po si kt ca to' opt (show 461 ≤ w by omega) h2
  exact c G B tri free ap ha po si kt ca to' opt (show 469 ≤ w by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1
